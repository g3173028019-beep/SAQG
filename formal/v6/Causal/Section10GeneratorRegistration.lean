import Causal.Section10GroupAveraging
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! §10.3 signed momentum readback on genuine pure-frame representatives,
strong generator intertwining, actual calibrated charge eigenmatrix
elements, and independence of group normalization. -/
open MeasureTheory Filter
open scoped InnerProductSpace
namespace SAQG.Causal.Section10
set_option autoImplicit false
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def HasCutStrongGenerator (D : FramePhaseGroup H) (ħ : ℝ) (f m : RadialBulkL2 H) : Prop :=
  HasDerivAt (fun t : ℝ => dressedTranslation D t f) ((Complex.I / (ħ:ℂ)) • m) 0

theorem original_strong_cut_generator_passthrough
    (A B : FramePhaseGroup H) (ħ : ℝ) (U : H ≃ₗᵢ[ℂ] H) (f m : RadialBulkL2 H)
    (M : HasCutStrongGenerator A ħ f m) :
    HasCutStrongGenerator B ħ (dressedCutStep A B U f) (dressedCutStep A B U m) := by
  let L := (dressedCutStep A B U).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have W := L.hasFDerivAt.comp_hasDerivAt (0:ℝ) M
  have R : (fun t => L (dressedTranslation A t f)) =
      (fun t => dressedTranslation B t (dressedCutStep A B U f)) := by
    funext t
    exact original_dressed_cut_step_preserves_relative_frame A B U t f
  change HasDerivAt (fun t => L (dressedTranslation A t f))
    (L ((Complex.I/(ħ:ℂ)) • m)) 0 at W
  rw [R] at W
  have E : L ((Complex.I/(ħ:ℂ)) • m) =
      (Complex.I/(ħ:ℂ)) • dressedCutStep A B U m := by
    change dressedCutStep A B U ((Complex.I/(ħ:ℂ)) • m) = _
    exact map_smul (dressedCutStep A B U) _ _
  rw [E] at W
  exact W

def physicalAreaPhase (ħ F A ell : ℝ) : ℂ :=
  Complex.exp (((4*ell*F*A/ħ:ℝ):ℂ)*Complex.I)

theorem physical_area_phase_derivative (ħ F A ell : ℝ) :
    HasDerivAt (physicalAreaPhase ħ F A)
      ((4*(F:ℂ)*(A:ℂ)/(ħ:ℂ))*Complex.I * physicalAreaPhase ħ F A ell) ell := by
  have h : HasDerivAt (fun t : ℝ => 4*t*F*A/ħ) (4*F*A/ħ) ell := by
    simpa only [id_eq, mul_one] using!
      ((((hasDerivAt_id ell).const_mul 4).mul_const F).mul_const A).div_const ħ
  unfold physicalAreaPhase
  have q := (h.ofReal_comp.mul_const Complex.I).cexp
  convert q using 1
  push_cast
  ring

def auxiliaryMomentumRepresentative (ħ : ℝ) (f : ℝ → H) (ell : ℝ) : H :=
  (-Complex.I*(ħ:ℂ)) • deriv f ell

def registeredEndpointAreaRepresentative (ħ a : ℝ) (f : ℝ → H) (ell : ℝ) : H :=
  ((a/ħ:ℝ):ℂ) • auxiliaryMomentumRepresentative ħ f ell

theorem original_geometric_charge_on_actual_eigenrepresentative
    (D : FramePhaseGroup H) (ħ F A ell : ℝ) (hħ : ħ ≠ 0)
    (ψ : H) (E : ∀ t, D.atFrame t ψ=physicalAreaPhase ħ F A t • ψ) :
    auxiliaryMomentumRepresentative ħ (fun t => D.atFrame t ψ) ell =
      ((4*F*A:ℝ):ℂ) • D.atFrame ell ψ := by
  have V := (physical_area_phase_derivative ħ F A ell).smul_const ψ
  unfold auxiliaryMomentumRepresentative
  simp_rw [E]
  rw [V.deriv, smul_smul, smul_smul]
  congr 1
  have hħ' : (ħ:ℂ) ≠ 0 := by exact_mod_cast hħ
  push_cast
  field_simp [hħ']
  ring_nf
  rw [Complex.I_sq]
  ring

theorem original_physical_area_registration_and_matching
    (D : FramePhaseGroup H) (ħ a F A ell : ℝ) (hħ : ħ ≠ 0) (hA : A ≠ 0)
    (ψ : H) (hψ : ψ ≠ 0) (E : ∀ t, D.atFrame t ψ=physicalAreaPhase ħ F A t • ψ) :
    registeredEndpointAreaRepresentative ħ a (fun t => D.atFrame t ψ) ell =
      ((4*a*F*A/ħ:ℝ):ℂ) • D.atFrame ell ψ ∧
    (registeredEndpointAreaRepresentative ħ a (fun t => D.atFrame t ψ) ell =
      (A:ℂ) • D.atFrame ell ψ ↔ 4*a*F=ħ) := by
  have Fm : registeredEndpointAreaRepresentative ħ a (fun t => D.atFrame t ψ) ell =
      ((4*a*F*A/ħ:ℝ):ℂ) • D.atFrame ell ψ := by
    rw [registeredEndpointAreaRepresentative,
      original_geometric_charge_on_actual_eigenrepresentative D ħ F A ell hħ ψ E, smul_smul]
    congr 1
    push_cast
    ring
  refine ⟨Fm,?_⟩
  rw [Fm]
  have hp : D.atFrame ell ψ ≠ 0 := (D.atFrame ell).map_ne_zero_iff.mpr hψ
  constructor
  · intro h
    have Xr : 4*a*F*A/ħ = A := by exact_mod_cast (smul_left_injective ℂ hp h)
    field_simp [hħ] at Xr
    exact Xr
  · intro h
    congr 1
    exact_mod_cast (show 4*a*F*A/ħ=A by rw [h]; field_simp)

theorem original_area_transition_measured_phase
    (D : FramePhaseGroup H) (ħ F a b ell : ℝ)
    (ψ ξ : H) (U : H →L[ℂ] H)
    (P : ∀ t, D.atFrame t ψ = physicalAreaPhase ħ F a t • ψ)
    (Q : ∀ t, D.atFrame t ξ = physicalAreaPhase ħ F b t • ξ) :
    ⟪ξ,D.atFrame ell (U (D.atFrame (-ell) ψ))⟫_ℂ =
      physicalAreaPhase ħ F (b-a) ell * ⟪ξ,U ψ⟫_ℂ := by
  have T := (D.atFrame (-ell)).inner_map_map ξ (D.atFrame ell (U (D.atFrame (-ell) ψ)))
  rw [D.phase_inverse] at T
  rw [← T, P, Q, map_smul, inner_smul_left, inner_smul_right]
  rw [← mul_assoc]
  congr 1
  unfold physicalAreaPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.original_strong_cut_generator_passthrough
#print axioms SAQG.Causal.Section10.physical_area_phase_derivative
#print axioms SAQG.Causal.Section10.original_geometric_charge_on_actual_eigenrepresentative
#print axioms SAQG.Causal.Section10.original_physical_area_registration_and_matching
#print axioms SAQG.Causal.Section10.original_area_transition_measured_phase
