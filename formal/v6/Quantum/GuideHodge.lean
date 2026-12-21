import Quantum.Guide
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A concrete closed, oriented finite sheet (the tetrahedral sphere) for
org:guide, 928–983. No claim about continuum elliptic operators, Stueckelberg
path measures, or open-sheet boundary domains is built into the definitions. -/
open Matrix Set Filter
open scoped BigOperators Matrix

namespace SAQG.Quantum.GuideHodge
noncomputable section
set_option maxHeartbeats 550000

abbrev C0 := Fin 4 → ℝ
abbrev C1 := Fin 6 → ℝ
abbrev C2 := Fin 4 → ℝ

/-- Edges 01,02,03,12,13,23. -/
def d0 : Matrix (Fin 6) (Fin 4) ℝ :=
  !![-1,1,0,0; -1,0,1,0; -1,0,0,1; 0,-1,1,0; 0,-1,0,1; 0,0,-1,1]

/-- Oriented faces −012,+013,−023,+123, the boundary of the oriented
tetrahedron. In the positive Euclidean cell metric the adjoints are transposes. -/
def d1 : Matrix (Fin 4) (Fin 6) ℝ :=
  !![-1,1,0,-1,0,0; 1,0,-1,0,1,0; 0,-1,1,0,0,-1; 0,0,0,1,-1,1]

def δ1 : Matrix (Fin 4) (Fin 6) ℝ := d0ᵀ
def δ2 : Matrix (Fin 6) (Fin 4) ℝ := d1ᵀ

theorem d0_adjoint (f : C0) (a : C1) : (d0 *ᵥ f) ⬝ᵥ a = f ⬝ᵥ (δ1 *ᵥ a) := by
  rw [δ1,dotProduct_transpose_mulVec,dotProduct_comm]

theorem d1_adjoint (a : C1) (b : C2) : (d1 *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (δ2 *ᵥ b) := by
  rw [δ2,dotProduct_transpose_mulVec,dotProduct_comm]

def scalarL : Matrix (Fin 4) (Fin 4) ℝ := δ1*d0
def edgeL : Matrix (Fin 6) (Fin 6) ℝ := d0*δ1+δ2*d1
def faceL : Matrix (Fin 4) (Fin 4) ℝ := d1*δ2
def allOnes : Matrix (Fin 4) (Fin 4) ℝ := fun _ _ => 1

theorem d_squared_zero : d1*d0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [d0,d1,Matrix.mul_apply,Fin.sum_univ_succ]

theorem delta_squared_zero : δ1*δ2 = 0 := by
  simpa only [δ1,δ2,Matrix.transpose_mul,Matrix.transpose_zero] using congrArg Matrix.transpose d_squared_zero

theorem scalarL_explicit : scalarL = (4:ℝ) • 1-allOnes := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [scalarL,δ1,d0,allOnes,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem faceL_explicit : faceL = (4:ℝ) • 1-allOnes := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [faceL,δ2,d1,allOnes,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

private theorem delta1_entries :
    δ1=!![-1,-1,-1,0,0,0; 1,0,0,-1,-1,0; 0,1,0,1,0,-1; 0,0,1,0,1,1] := by
  ext i j
  simp only [δ1,Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> rfl

private theorem delta2_entries :
    δ2=!![-1,1,0,0; 1,0,-1,0; 0,-1,1,0; -1,0,0,1; 0,1,0,-1; 0,0,-1,1] := by
  ext i j
  simp only [δ2,Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> rfl

theorem edgeL_explicit : edgeL = (4:ℝ) • 1 := by
  rw [edgeL,delta1_entries,delta2_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [d0,d1,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem exact_coexact_orthogonal (f : C0) (g : C2) :
    (d0 *ᵥ f) ⬝ᵥ (δ2 *ᵥ g) = 0 := by
  rw [d0_adjoint,Matrix.mulVec_mulVec,delta_squared_zero,zero_mulVec,dotProduct_zero]

theorem edge_hodge_decomposition (a : C1) :
    a = d0 *ᵥ ((1/4:ℝ) • (δ1 *ᵥ a)) + δ2 *ᵥ ((1/4:ℝ) • (d1 *ᵥ a)) := by
  rw [Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    ← smul_add,← Matrix.add_mulVec,← edgeL,edgeL_explicit,Matrix.smul_mulVec,one_mulVec,
    smul_smul]
  norm_num

theorem edge_exact_spectral (f : C0) : edgeL *ᵥ (d0 *ᵥ f) = (4:ℝ) • (d0 *ᵥ f) := by
  rw [edgeL_explicit,Matrix.smul_mulVec,one_mulVec]

theorem edge_coexact_spectral (g : C2) :
    δ1 *ᵥ (δ2 *ᵥ g)=0 ∧ (δ2*d1) *ᵥ (δ2 *ᵥ g)=(4:ℝ) • (δ2 *ᵥ g) := by
  have hz : δ1 *ᵥ (δ2 *ᵥ g)=0 := by rw [Matrix.mulVec_mulVec,delta_squared_zero,zero_mulVec]
  refine ⟨hz,?_⟩
  have hl : edgeL *ᵥ (δ2 *ᵥ g)=(4:ℝ) • (δ2 *ᵥ g) := by
    rw [edgeL_explicit,Matrix.smul_mulVec,one_mulVec]
  simpa [edgeL,Matrix.add_mulVec,← Matrix.mulVec_mulVec,hz] using hl

/-- Conserved source δ₁j=0 and positive massive Proca equation imply the
actual coclosed constraint. No transversality is assumed on the solution. -/
theorem massive_transversality (a j : C1) (z : ℝ) (hz : z ≠ 0)
    (hJ : δ1 *ᵥ j = 0) (hEq : (δ2*d1+z • 1) *ᵥ a = j) :
    δ1 *ᵥ a = 0 := by
  have h := congrArg (fun v : C1 => δ1 *ᵥ v) hEq
  have h0 : δ1 *ᵥ (δ2 *ᵥ (d1 *ᵥ a)) = 0 := by
    rw [Matrix.mulVec_mulVec,delta_squared_zero,zero_mulVec]
  have h' : z • (δ1 *ᵥ a) = 0 := by
    simpa [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec,h0,hJ] using h
  exact (smul_eq_zero.mp h').resolve_left hz

theorem coclosed_is_coexact (a : C1) (h : δ1 *ᵥ a=0) :
    a=δ2 *ᵥ ((1/4:ℝ) • (d1 *ᵥ a)) := by
  simpa [h] using edge_hodge_decomposition a

/-- The potential on an unconstrained finite one-form is the Maxwell
quadratic plus the Proca mass, with a true adjoint in its variation. -/
def procaPotential (z : ℝ) (a : C1) : ℝ :=
  ((d1 *ᵥ a) ⬝ᵥ (d1 *ᵥ a)+z*(a ⬝ᵥ a))/2

theorem proca_exact_variation (z t : ℝ) (a b : C1) :
    procaPotential z (a+t • b) =
      procaPotential z a+t*(b ⬝ᵥ ((δ2*d1+z • 1) *ᵥ a))+t^2*procaPotential z b := by
  have hAdj := d1_adjoint b (d1 *ᵥ a)
  simp only [procaPotential,Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,add_dotProduct,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,Matrix.add_mulVec,Matrix.smul_mulVec,one_mulVec,
    ← Matrix.mulVec_mulVec,← hAdj]
  rw [dotProduct_comm (d1 *ᵥ a) (d1 *ᵥ b),dotProduct_comm a b]
  ring

/-- One normal polar component and the two already checked real Majorana
components, kept distinct from the tangential one-form alternative. -/
def polarReflection : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1,1,-1,1]
def normalPolar (f : ℝ) : Fin 4 → ℝ := ![0,0,f,0]
def realSpinorEmbedding (u : Fin 2 → ℝ) : Fin 4 → ℝ := ![u 0,0,u 1,0]
def guideGamma0 : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;-1,0]
def guideGamma3 : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1,-1]

theorem polar_projection_exact (f : Fin 4 → ℝ) :
    polarReflection *ᵥ f = -f ↔ f=normalPolar (f 2) := by
  constructor
  · intro h
    have h0 := congrFun h (0:Fin 4)
    have h1 := congrFun h (1:Fin 4)
    have h3 := congrFun h (3:Fin 4)
    simp [polarReflection,Matrix.mulVec_diagonal] at h0 h1 h3
    have z0 : f 0=0 := by linarith
    have z1 : f 1=0 := by linarith
    have z3 : f 3=0 := by linarith
    funext i
    fin_cases i <;> simp [normalPolar,z0,z1,z3]
  · intro h
    have he (v : ℝ) : polarReflection *ᵥ normalPolar v = -normalPolar v := by
      funext i; fin_cases i <;> simp [normalPolar,polarReflection,Matrix.mulVec_diagonal]
    rw [h]
    exact he _

theorem actual_two_component_gamma (u : Fin 2 → ℝ) :
    guideReflect *ᵥ realSpinorEmbedding u = -realSpinorEmbedding u ∧
    gamma0 *ᵥ realSpinorEmbedding u = realSpinorEmbedding (guideGamma0 *ᵥ u) ∧
    gamma3 *ᵥ realSpinorEmbedding u = realSpinorEmbedding (guideGamma3 *ᵥ u) := by
  refine ⟨(guide_negative_components _).mpr (by simp [realSpinorEmbedding]),?_,?_⟩
  · funext i
    fin_cases i <;> simp [gamma0,guideGamma0,realSpinorEmbedding,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · funext i
    fin_cases i <;> simp [gamma3,guideGamma3,realSpinorEmbedding,Matrix.mulVec_diagonal]

/-- The finite normal-displacement component with no normal gradients:
after projecting, proper axial differentiation and mass see one scalar,
not a moving support-connection term. -/
def normalCell (f : C0) (mu : Fin 4) : C0 := if mu=2 then f else 0
def normalScalarPotential (z : ℝ) (f : C0) : ℝ :=
  ((d0 *ᵥ f) ⬝ᵥ (d0 *ᵥ f)+z*(f ⬝ᵥ f))/2

theorem normal_projection_potential (z : ℝ) (f : C0) :
    (∑ mu : Fin 4, normalScalarPotential z (normalCell f mu)) = normalScalarPotential z f := by
  simp [Fin.sum_univ_succ,normalCell,normalScalarPotential]

/-- Positive-mode eigenframe for scalar 0- and face 2-cochains.
Columns are the constant vector and three actual independent
zero-sum differences, rather than an assumed positive spectrum. -/
def scalarFrame : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,1,0,0; 1,0,1,0; 1,0,0,1; 1,-1,-1,-1]
def scalarFrameInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/4,1/4,1/4,1/4; 3/4,-1/4,-1/4,-1/4; -1/4,3/4,-1/4,-1/4; -1/4,-1/4,3/4,-1/4]
def scalarDiag : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![0,4,4,4]

theorem scalar_frame_inverse : scalarFrame*scalarFrameInv=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [scalarFrame,scalarFrameInv,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem scalar_spectrum_frame : scalarL*scalarFrame=scalarFrame*scalarDiag := by
  rw [scalarL_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [allOnes,scalarFrame,scalarDiag,Matrix.mul_apply,Fin.sum_univ_succ,
      Matrix.one_apply,Matrix.diagonal_apply]

theorem face_spectrum_frame : faceL*scalarFrame=scalarFrame*scalarDiag := by
  rw [faceL_explicit,← scalarL_explicit]
  exact scalar_spectrum_frame

private theorem h0_const_iff (f : C0) :
    scalarL *ᵥ f=0 ↔ ∀ i, f i=f 0 := by
  have he (i : Fin 4) :
      (scalarL *ᵥ f) i=4*f i-∑ j : Fin 4, f j := by
    rw [scalarL_explicit,Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply]
    simp [allOnes,Matrix.mulVec,dotProduct,smul_eq_mul]
  constructor
  · intro h i
    have hi := congrFun h i
    have hzero := congrFun h (0:Fin 4)
    rw [he] at hi hzero
    change 4*f i-(∑ j : Fin 4, f j)=0 at hi
    change 4*f 0-(∑ j : Fin 4, f j)=0 at hzero
    linarith
  · intro h
    funext i
    rw [he,h i]
    simp_rw [h]
    simp

def harmonic0 := LinearMap.ker scalarL.mulVecLin
def harmonic1 := LinearMap.ker edgeL.mulVecLin
def harmonic2 := LinearMap.ker faceL.mulVecLin

private def constantHarmonics :
    ℝ ≃ₗ[ℝ] harmonic0 where
  toFun c := ⟨fun _ => c, by
    change (fun _ : Fin 4 => c) ∈ LinearMap.ker scalarL.mulVecLin
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
    exact (h0_const_iff _).mpr fun _ => rfl⟩
  invFun f := f.val 0
  left_inv _ := rfl
  right_inv f := by
    have hf : scalarL *ᵥ f.val=0 := by
      have hh : f.val ∈ LinearMap.ker scalarL.mulVecLin := f.property
      rw [LinearMap.mem_ker,Matrix.mulVecLin_apply] at hh
      exact hh
    exact Subtype.ext (funext fun i => ((h0_const_iff f.val).mp hf i).symm)
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem harmonic_one_trivial : harmonic1=⊥ := by
  apply (Submodule.eq_bot_iff harmonic1).mpr
  intro a ha
  rw [harmonic1,LinearMap.mem_ker,Matrix.mulVecLin_apply] at ha
  rw [edgeL_explicit,Matrix.smul_mulVec,one_mulVec] at ha
  exact (smul_eq_zero.mp ha).resolve_left (by norm_num)

def b0 : ℕ := Module.finrank ℝ harmonic0
def b1 : ℕ := Module.finrank ℝ harmonic1
def b2 : ℕ := Module.finrank ℝ harmonic2

theorem actual_harmonic_multiplicities : b0=1 ∧ b1=0 ∧ b2=1 := by
  have h0 := constantHarmonics.finrank_eq
  rw [CommSemiring.finrank_self] at h0
  have hfaces : harmonic2=harmonic0 := by unfold harmonic2 harmonic0; rw [faceL_explicit,← scalarL_explicit]
  exact ⟨h0.symm,by rw [b1,harmonic_one_trivial,finrank_bot],by rw [b2,hfaces]; exact h0.symm⟩

/-- Each of the two positive one-form sectors has exactly three modes,
forced by the kernels of the actual incidence adjoints. -/
theorem exact_coexact_multiplicities :
    Module.finrank ℝ (LinearMap.range d0.mulVecLin)=3 ∧
    Module.finrank ℝ (LinearMap.range δ2.mulVecLin)=3 := by
  have hz0 (c : ℝ) : d0 *ᵥ (fun _ => c)=0 := by
    funext i
    fin_cases i <;> norm_num [d0,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  have hz2 (c : ℝ) : δ2 *ᵥ (fun _ => c)=0 := by
    funext i
    fin_cases i <;> norm_num [δ2,d1,Matrix.transpose_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  have hk0 : LinearMap.ker d0.mulVecLin=harmonic0 := by
    ext f
    simp only [harmonic0,LinearMap.mem_ker,Matrix.mulVecLin_apply]
    constructor
    · intro h
      simp [scalarL,← Matrix.mulVec_mulVec,h]
    · intro h
      have hf : f=(fun _ => f 0) := funext ((h0_const_iff f).mp h)
      rw [hf]
      exact hz0 _
  have hk2 : LinearMap.ker δ2.mulVecLin=harmonic0 := by
    ext f
    simp only [harmonic0,LinearMap.mem_ker,Matrix.mulVecLin_apply]
    constructor
    · intro h
      rw [scalarL_explicit,← faceL_explicit,faceL,← Matrix.mulVec_mulVec,h,mulVec_zero]
    · intro h
      have hf : f=(fun _ => f 0) := funext ((h0_const_iff f).mp h)
      rw [hf]
      exact hz2 _
  have h0 : Module.finrank ℝ harmonic0=1 := actual_harmonic_multiplicities.1
  have hr0 := d0.mulVecLin.finrank_range_add_finrank_ker
  have hr2 := δ2.mulVecLin.finrank_range_add_finrank_ker
  rw [hk0,h0,Module.finrank_pi,Fintype.card_fin] at hr0
  rw [hk2,h0,Module.finrank_pi,Fintype.card_fin] at hr2
  omega

def eulerCharacteristic : ℤ := (Fintype.card (Fin 4) : ℤ)-Fintype.card (Fin 6)+Fintype.card (Fin 4)

theorem actual_harmonic_euler :
    (b0 : ℤ)-(b1:ℤ)+(b2:ℤ)=eulerCharacteristic ∧
    (b1 : ℤ)-2*(b0:ℤ)= -eulerCharacteristic := by
  obtain ⟨h0,h1,h2⟩ := actual_harmonic_multiplicities
  norm_num [eulerCharacteristic,h0,h1,h2]

/-- One explicitly realized positive-mode time evolution, valid for each
transverse coexact datum, using the actual finite Proca equation. -/
def cosineMode {n : Type*} (z : ℝ) (a : n → ℝ) (t : ℝ) : n → ℝ :=
  Real.cos (Real.sqrt (4+z)*t) • a

theorem cosine_mode_acceleration {n : Type*} [Fintype n] (z : ℝ) (hz : 0 ≤ z)
    (a : n → ℝ) (t : ℝ) :
    deriv (deriv (cosineMode z a)) t = (-(4+z)*Real.cos (Real.sqrt (4+z)*t)) • a := by
  let k := Real.sqrt (4+z)
  have hk : k^2=4+z := Real.sq_sqrt (by positivity)
  have hc (w : ℝ) : HasDerivAt (cosineMode z a) ((-Real.sin (k*w)*k) • a) w := by
    have hh := ((hasDerivAt_id w).const_mul k).cos.smul_const a
    change HasDerivAt (fun y => Real.cos (k*y) • a) _ _
    simpa only [id,mul_one] using hh
  have hs : HasDerivAt (fun w => (-Real.sin (k*w)*k) • a)
      ((-(k^2)*Real.cos (k*t)) • a) t := by
    have hh := (((hasDerivAt_id t).const_mul k).sin).neg.mul_const k
    have hs' : HasDerivAt (fun w => -Real.sin (k*w)*k) (-(k^2)*Real.cos (k*t)) t := by
      have he : (fun y : ℝ => (-fun x : ℝ => Real.sin (k*id x)) y*k) =
          (fun w : ℝ => -Real.sin (k*w)*k) := by
        funext w
        simp
      rw [he] at hh
      convert hh using 1
      simp only [id,mul_one,pow_two]
      ring
    exact hs'.smul_const a
  have hfun : deriv (cosineMode z a) = fun w => (-Real.sin (k*w)*k) • a :=
    funext fun w => (hc w).deriv
  rw [hfun,hs.deriv,hk]

theorem concrete_proca_evolution (z : ℝ) (hz : 0 ≤ z) (g : C2) (t : ℝ) :
    let A := cosineMode z (δ2 *ᵥ g)
    δ1 *ᵥ A t=0 ∧
    deriv (deriv A) t+(δ2*d1+z • 1) *ᵥ A t=0 := by
  dsimp only
  obtain ⟨hC,hS⟩ := edge_coexact_spectral g
  refine ⟨by simp [cosineMode,Matrix.mulVec_smul,hC],?_⟩
  rw [cosine_mode_acceleration z hz]
  simp only [cosineMode,Matrix.add_mulVec,Matrix.mulVec_smul,hS,Matrix.smul_mulVec,one_mulVec]
  funext i
  simp [Pi.add_apply,smul_eq_mul]
  ring

/-- Same nonzero λ=4 for an actual complementary zero-mean scalar datum. -/
theorem zero_mean_scalar_evolution (z : ℝ) (hz : 0 ≤ z) (f : C0)
    (hmean : ∑ i, f i=0) (t : ℝ) :
    let F := cosineMode z f
    deriv (deriv F) t+(scalarL+z • 1) *ᵥ F t=0 := by
  have hS : scalarL *ᵥ f=(4:ℝ) • f := by
    rw [scalarL_explicit,Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec]
    have hall : allOnes *ᵥ f=0 := by
      funext i
      simpa [allOnes,Matrix.mulVec,dotProduct] using hmean
    rw [hall,sub_zero]
  dsimp only
  rw [cosine_mode_acceleration z hz]
  simp only [cosineMode,Matrix.add_mulVec,Matrix.mulVec_smul,hS,Matrix.smul_mulVec,one_mulVec]
  funext i
  simp [Pi.add_apply,smul_eq_mul]
  ring

theorem scalar_shifted_det (z : ℝ) : (scalarL+z • 1).det=z*(4+z)^3 := by
  have hU : scalarFrame.det ≠ 0 := by
    have h := congrArg Matrix.det scalar_frame_inverse
    rw [det_mul,det_one] at h
    intro h0
    rw [h0,zero_mul] at h
    exact zero_ne_one h
  have hD : (scalarL+z • 1)*scalarFrame = scalarFrame*(scalarDiag+z • 1) := by
    rw [Matrix.add_mul,Matrix.mul_add,scalar_spectrum_frame,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  have hdet := congrArg Matrix.det hD
  rw [det_mul,det_mul,mul_comm scalarFrame.det] at hdet
  rw [mul_right_cancel₀ hU hdet]
  have hDiag : scalarDiag+z • 1=diagonal ![z,4+z,4+z,4+z] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [scalarDiag,Matrix.one_apply,Matrix.diagonal_apply]
  rw [hDiag,det_diagonal]
  simp [Fin.prod_univ_succ,pow_succ,mul_comm]

theorem edge_shifted_det (z : ℝ) : (edgeL+z • 1).det=(4+z)^6 := by
  rw [edgeL_explicit,← add_smul,det_smul,det_one,mul_one,Fintype.card_fin]

/-- A genuine finite one-form determinant and two scalar factors:
one constraint subtraction in covariant Proca and one for comparison
with the normal scalar. The constraint measure is the manuscript's
prescription, not inferred from naive counting of oscillator energies. -/
def normalScalarDet (z muSq : ℝ) : ℝ := (scalarL+z • 1).det/muSq^4
def oneFormDet (z muSq : ℝ) : ℝ := (edgeL+z • 1).det/muSq^6
def covariantProcaDet (z muSq : ℝ) : ℝ := oneFormDet z muSq/normalScalarDet z muSq
def procaMinusNormalGamma (hbar z muSq : ℝ) : ℝ :=
  hbar/2*Real.log (covariantProcaDet z muSq/normalScalarDet z muSq)

theorem exact_finite_det_ratio (z muSq : ℝ) (hz : 0 < z) (hm : 0 < muSq) :
    covariantProcaDet z muSq/normalScalarDet z muSq=(z/muSq)⁻¹^2 := by
  rw [covariantProcaDet,oneFormDet,normalScalarDet,scalar_shifted_det,edge_shifted_det]
  have hk : 4+z ≠ 0 := (by positivity : 0<4+z).ne'
  field_simp [hz.ne',hm.ne',hk]

theorem exact_finite_euler_action (hbar z muSq : ℝ) (hz : 0 < z) (hm : 0 < muSq) :
    procaMinusNormalGamma hbar z muSq =
      hbar/2*((b1:ℝ)-2*(b0:ℝ))*Real.log (z/muSq) ∧
    procaMinusNormalGamma hbar z muSq =
      -(hbar/2)*(eulerCharacteristic:ℝ)*Real.log (z/muSq) := by
  obtain ⟨h0,h1,_⟩ := actual_harmonic_multiplicities
  rw [procaMinusNormalGamma,exact_finite_det_ratio z muSq hz hm,Real.log_pow,Real.log_inv]
  norm_num [h0,h1,eulerCharacteristic]
  ring

/-- Discrete scalar-curvature volume of the equilateral reference sphere:
each vertex meets the three faces not opposite it, with corner π/3, and
scalar curvature is twice the angle deficit. -/
def vertexIntegratedR (v : Fin 4) : ℝ :=
  2*(2*Real.pi-(∑ _f ∈ Finset.univ.erase v, Real.pi/3))
def integratedReferenceR : ℝ := ∑ v : Fin 4, vertexIntegratedR v

theorem discrete_curvature_euler : integratedReferenceR=4*Real.pi*(eulerCharacteristic:ℝ) := by
  have h (v : Fin 4) : (Finset.univ.erase v : Finset (Fin 4)).card=3 := by
    simp
  simp [integratedReferenceR,vertexIntegratedR,Finset.sum_const,h,eulerCharacteristic,nsmul_eq_mul]
  ring

/-- ΔB extracted from Γ_E ⊃ −∫B R: constant z and common curvature
subtraction, on this boundary-free reference sheet. -/
def deltaB (hbar z muSq : ℝ) : ℝ :=
  -(procaMinusNormalGamma hbar z muSq)/integratedReferenceR

theorem euler_coefficient_shift (hbar z muSq : ℝ) (hz : 0 < z) (hm : 0 < muSq) :
    deltaB hbar z muSq = hbar/(8*Real.pi)*Real.log (z/muSq) := by
  rw [deltaB,(exact_finite_euler_action hbar z muSq hz hm).2,discrete_curvature_euler]
  norm_num [eulerCharacteristic]
  field_simp [Real.pi_ne_zero]
  ring

theorem euler_response_derivative (hbar muSq x zp : ℝ) (z : ℝ → ℝ)
    (hm : 0 < muSq) (hz0 : 0 < z x) (hz : HasDerivAt z zp x) :
    HasDerivAt (fun y => deltaB hbar (z y) muSq)
      (hbar*zp/(8*Real.pi*z x)) x := by
  have ht : HasDerivAt (fun y => hbar/(8*Real.pi)*Real.log (z y/muSq))
      (hbar*zp/(8*Real.pi*z x)) x := by
    have h := ((hz.div_const muSq).log (div_pos hz0 hm).ne').const_mul (hbar/(8*Real.pi))
    convert h using 1
    field_simp [hm.ne',hz0.ne',Real.pi_ne_zero]
  apply ht.congr_of_eventuallyEq
  filter_upwards [hz.continuousAt.eventually (Ioi_mem_nhds hz0)] with y hy
  exact euler_coefficient_shift hbar (z y) muSq hy hm

end

#print axioms d0_adjoint
#print axioms d1_adjoint
#print axioms d_squared_zero
#print axioms edge_hodge_decomposition
#print axioms exact_coexact_orthogonal
#print axioms actual_harmonic_multiplicities
#print axioms exact_coexact_multiplicities
#print axioms massive_transversality
#print axioms proca_exact_variation
#print axioms actual_two_component_gamma
#print axioms polar_projection_exact
#print axioms normal_projection_potential
#print axioms concrete_proca_evolution
#print axioms zero_mean_scalar_evolution
#print axioms exact_finite_det_ratio
#print axioms exact_finite_euler_action
#print axioms discrete_curvature_euler
#print axioms euler_response_derivative

end SAQG.Quantum.GuideHodge

