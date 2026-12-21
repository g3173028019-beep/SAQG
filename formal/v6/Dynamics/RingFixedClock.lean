import Dynamics.RingUniformCalibration
import Dynamics.RingSeamMinimum
import Quantum.MatrixClock
import Mathlib.Analysis.Matrix.Order

/-! The finite-ring uniform material clock uses the very same occupied
guide work as its temporal shear calibration. Its stationary sector
holds the finite physical Hamiltonian fixed and uses K=ρH_g. No length
kinetic coefficient or moving load law is identified with its charge
phase. The measured guide ground/register condition is an input. -/
noncomputable section
open Matrix Set SAQG.Quantum SAQG.Quantum.MatrixClock
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
namespace SAQG.Full.Dynamics

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Fixed undriven proper Hamiltonian under the spatially uniform
accelerated lapse. No parameter in H_g is changed by this lapse. -/
theorem fixedClock_uniform_lapse (C : ClockSpec κ) (ρ v : ℝ)
    (hK : C.K=(ρ:ℂ) • C.Hg) :
    C.Hg-(v:ℂ) • C.K=((1-ρ*v:ℝ):ℂ) • C.Hg := by
  rw [hK,smul_smul]
  push_cast
  rw [sub_smul,one_smul,mul_comm (v:ℂ) (ρ:ℂ)]

theorem fixedClock_uniform_commutes (C : ClockSpec κ) (ρ : ℝ)
    (hK : C.K=(ρ:ℂ) • C.Hg) : Commute C.Hg C.K := by
  rw [hK]
  change C.Hg*((ρ:ℂ) • C.Hg)=((ρ:ℂ) • C.Hg)*C.Hg
  rw [Matrix.mul_smul,Matrix.smul_mul]

theorem fixedClock_rail_posSemidef (C : ClockSpec κ) (P : ℝ) :
    (C.railInGuide P).PosSemidef := by
  unfold ClockSpec.railInGuide
  apply PosSemidef.mul_mul_conjTranspose_same
  rw [posSemidef_diagonal_iff]
  intro i
  exact_mod_cast railCost_nonnegative C.inertia C.rateCap
      (P-C.K_hermitian.eigenvalues i) C.inertia_pos

/-- The true finite clock functional calculus annihilates the guide
vector at its own registered charge, not at an independently adjusted
torque. The proof does not suppose that H_g is diagonal in a generic
clock setup. -/
theorem fixedClock_rail_mulVec_zero (C : ClockSpec κ) (P : ℝ) (v : κ→ℂ)
    (hK : C.K *ᵥ v = (P:ℂ) • v) : C.railInGuide P *ᵥ v=0 := by
  let U : Matrix κ κ ℂ := C.K_hermitian.eigenvectorUnitary
  let d : κ→ℂ := fun i => C.K_hermitian.eigenvalues i
  let f : κ→ℂ := fun i => (railCost C.inertia C.rateCap (P-C.K_hermitian.eigenvalues i):ℝ)
  let y := Uᴴ *ᵥ v
  have hU : Uᴴ*U=1 := Unitary.coe_star_mul_self C.K_hermitian.eigenvectorUnitary
  have hKU : Uᴴ*C.K=diagonal d*Uᴴ := by
    rw [show C.K=U*diagonal d*Uᴴ from C.K_hermitian.spectral_theorem]
    calc
      _ = (Uᴴ*U)*diagonal d*Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,one_mul]
  have hD : diagonal d *ᵥ y = (P:ℂ) • y := by
    unfold y
    rw [Matrix.mulVec_mulVec,← hKU,← Matrix.mulVec_mulVec,hK,Matrix.mulVec_smul]
  have hF : diagonal f *ᵥ y=0 := by
    funext i
    rw [Matrix.mulVec_diagonal,Pi.zero_apply]
    have hi := congrFun hD i
    change (diagonal d *ᵥ y) i = (P:ℂ)*y i at hi
    rw [Matrix.mulVec_diagonal] at hi
    by_cases hz : y i=0
    · rw [hz,mul_zero]
    · have hEq : d i = (P:ℂ) := mul_right_cancel₀ hz hi
      have hr : C.K_hermitian.eigenvalues i=P := Complex.ofReal_injective hEq
      simp [f,hr,railCost_zero]
  change (U*diagonal f*Uᴴ)*ᵥ v=0
  calc
    _ = U *ᵥ (diagonal f *ᵥ y) := by unfold y; simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
    _ = _ := by rw [hF,Matrix.mulVec_zero]

theorem fixedClock_uniform_ground (C : ClockSpec κ) (ρ E ω : ℝ) (v : κ→ℂ)
    (hK : C.K = (ρ:ℂ) • C.Hg)
    (hV : C.Hg *ᵥ v = (E:ℂ) • v)
    (hG : (C.Hg-(E:ℂ) • (1:Matrix κ κ ℂ)).PosSemidef) :
    let P := ρ*E
    let en := (E+C.restEnergy-P*ω : ℝ)
    (C.energy ω P-(en:ℂ) • (1:Matrix κ κ ℂ)).PosSemidef ∧
      C.energy ω P *ᵥ v = (en:ℂ) • v := by
  intro P en
  have hKV : C.K *ᵥ v=(P:ℂ) • v := by
    rw [hK,Matrix.smul_mulVec,hV,smul_smul,show (P:ℂ)=(ρ:ℂ)*(E:ℂ) by norm_num [P]]
  have hR := fixedClock_rail_mulVec_zero C P v hKV
  constructor
  · have he : C.energy ω P-(en:ℂ) • (1:Matrix κ κ ℂ) =
        (C.Hg-(E:ℂ) • 1)+C.railInGuide P := by
      unfold ClockSpec.energy en
      push_cast
      simp only [sub_smul,add_smul]
      abel
    rw [he]
    exact hG.add (fixedClock_rail_posSemidef C P)
  · unfold ClockSpec.energy en
    rw [Matrix.add_mulVec,Matrix.add_mulVec,hV,hR,add_zero,Matrix.smul_mulVec,
      Matrix.one_mulVec,← add_smul]
    push_cast
    congr 1
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The physical clock's ground energy, axial rest work, actual angular
charge, and the positive direct shear slope are tied to one and the
same *finite* ring. The selected charge factor is exact in the
existing complex matrix clock, not an extra kinematic coupling. -/
theorem fixedRingClock_joint_readout (S : SpectralPort ι) (C : ClockSpec κ)
    (M x a b θ l δ ρ ω t : ℝ) (v : κ→ℂ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hθ : θ=0 ∨ θ=Real.pi)
    (hl : 0 < l) (hd : 0 < δ) (hρ : 0 < ρ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hK : C.K=(ρ:ℂ) • C.Hg)
    (hQuiet :
      let E := M*(l*ringImageEnergy (loadedAxialHeat S x a b δ ha hb hd hg) θ l)
      C.Hg *ᵥ v=(E:ℂ) • v ∧ (C.Hg-(E:ℂ) • (1:Matrix κ κ ℂ)).PosSemidef) :
    let J := ringImageEnergy (loadedAxialHeat S x a b δ ha hb hd hg) θ l
    let E := M*(l*J)
    let P := ρ*E
    let A := 2*Real.pi*ρ*l
    let en := (E+C.restEnergy-P*ω : ℝ)
    HasDerivWithinAt (loadedTemporalZKernel S M x a b θ l) (P/(2*A)) (Ici 0) 0 ∧
      (C.energy ω P-(en:ℂ) • (1:Matrix κ κ ℂ)).PosSemidef ∧
      C.energy ω P *ᵥ v=(en:ℂ) • v ∧
      phase (C.energy ω) t P=Complex.exp (Complex.I*((P*t*ω:ℝ):ℂ)) • phase (C.energy 0) t P := by
  intro J E P A en
  have hTurn : occupiedRingTurnReadout M l ρ J=P/(2*A) := by
    unfold occupiedRingTurnReadout P E A
    ring
  have hSlope := loadedTemporalZ_hasDerivWithinAt_lever S M x a b θ l δ ρ hx ha hb hθ hl hd hρ hg
  change HasDerivWithinAt (loadedTemporalZKernel S M x a b θ l) (occupiedRingTurnReadout M l ρ J)
    (Ici 0) 0 at hSlope
  rw [hTurn] at hSlope
  exact ⟨hSlope,(fixedClock_uniform_ground C ρ E ω v hK hQuiet.1 hQuiet.2).1,
    (fixedClock_uniform_ground C ρ E ω v hK hQuiet.1 hQuiet.2).2,C.selected_charge_phase ω t P⟩

def loadedQuartetTemporalZ (S : SpectralPort ι) (M x a b l z : ℝ) : ℝ :=
  (loadedTemporalZKernel S M x a b 0 l z+3*loadedTemporalZKernel S M x a b Real.pi l z)/4

theorem loadedQuartetTemporalZ_hasDerivWithinAt (S : SpectralPort ι)
    (M x a b l δ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < l) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    HasDerivWithinAt (loadedQuartetTemporalZ S M x a b l)
      (M/(4*Real.pi)*seamMeanDensity (loadedAxialHeat S x a b δ ha hb hd hg) l) (Ici 0) 0 := by
  have h0 := loadedTemporalZ_hasDerivWithinAt S M x a b 0 l δ hx ha hb (Or.inl rfl) hl hd hg
  have hπ := loadedTemporalZ_hasDerivWithinAt S M x a b Real.pi l δ hx ha hb (Or.inr rfl) hl hd hg
  have H := (h0.add (hπ.const_mul 3)).div_const 4
  change HasDerivWithinAt
    (fun z => (loadedTemporalZKernel S M x a b 0 l z+3*loadedTemporalZKernel S M x a b Real.pi l z)/4) _ _ _
  unfold seamMeanDensity
  convert H using 1
  ring

/-- The four-channel reflection has fixed one-plus-three occupation.
The measured charge also belongs to that fixed finite material body;
the claim does not compare it to a different clock normalization. -/
theorem fixedQuartetRingClock_joint_readout (S : SpectralPort ι) (C : ClockSpec κ)
    (M x a b l δ ρ ω t : ℝ) (v : κ→ℂ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < l) (hd : 0 < δ) (hρ : 0 < ρ) (hg : ∀ i, δ ≤ S.mass i^2)
    (hK : C.K=(ρ:ℂ) • C.Hg)
    (hQuiet :
      let E := M*(l*seamMeanDensity (loadedAxialHeat S x a b δ ha hb hd hg) l)
      C.Hg *ᵥ v=(E:ℂ) • v ∧ (C.Hg-(E:ℂ) • (1:Matrix κ κ ℂ)).PosSemidef) :
    let J := seamMeanDensity (loadedAxialHeat S x a b δ ha hb hd hg) l
    let E := M*(l*J)
    let P := ρ*E
    let A := 2*Real.pi*ρ*l
    let en := (E+C.restEnergy-P*ω : ℝ)
    HasDerivWithinAt (loadedQuartetTemporalZ S M x a b l) (P/(2*A)) (Ici 0) 0 ∧
      (C.energy ω P-(en:ℂ) • (1:Matrix κ κ ℂ)).PosSemidef ∧
      C.energy ω P *ᵥ v=(en:ℂ) • v ∧
      phase (C.energy ω) t P=Complex.exp (Complex.I*((P*t*ω:ℝ):ℂ)) • phase (C.energy 0) t P := by
  intro J E P A en
  have hTurn : P/(2*A)=M/(4*Real.pi)*J := by
    unfold P E A
    field_simp [Real.pi_ne_zero,hρ.ne',hl.ne']
    ring
  have h := loadedQuartetTemporalZ_hasDerivWithinAt S M x a b l δ hx ha hb hl hd hg
  rw [hTurn]
  exact ⟨h,(fixedClock_uniform_ground C ρ E ω v hK hQuiet.1 hQuiet.2).1,
    (fixedClock_uniform_ground C ρ E ω v hK hQuiet.1 hQuiet.2).2,C.selected_charge_phase ω t P⟩

#print axioms fixedClock_uniform_lapse
#print axioms fixedClock_rail_mulVec_zero
#print axioms fixedClock_uniform_ground
#print axioms fixedRingClock_joint_readout
#print axioms fixedQuartetRingClock_joint_readout
end SAQG.Full.Dynamics
