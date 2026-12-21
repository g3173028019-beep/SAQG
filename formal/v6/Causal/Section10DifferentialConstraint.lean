import Causal.Section10GeneratorRegistration
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The differential comparison G=Pℓ−2J on an individual tensor test
with vector in the geometric charge domain. The global finite-translation
constraint was proved separately and does not require bounded J. -/
open MeasureTheory
namespace SAQG.Causal.Section10
set_option autoImplicit false
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def HasUnsplitCharge (D : FramePhaseGroup H) (ħ : ℝ) (v Jv : H) : Prop :=
  HasDerivAt (fun t : ℝ => D.atFrame t v) ((2*Complex.I/(ħ:ℂ)) • Jv) 0

theorem original_differential_constraint_is_radial_momentum_minus_two_charge
    (D : FramePhaseGroup H) (ħ : ℝ) (hħ : ħ≠0) (φ : ℝ → ℂ)
    (x : ℝ) (φD : DifferentiableAt ℝ φ x) (v Jv : H)
    (J : HasUnsplitCharge D ħ v Jv) :
    (-Complex.I*(ħ:ℂ)) • deriv (fun t : ℝ => D.atFrame (-t) (φ (x+t) • v)) 0 =
      auxiliaryMomentumRepresentative ħ (fun y => φ y • v) x - (2:ℂ) • (φ x • Jv) := by
  have C : HasDerivAt (fun t : ℝ => x+t) 1 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_add x
  have H₁ : HasDerivAt (fun t : ℝ => φ (x+t)) (deriv φ x) 0 := by
    have W := φD.hasDerivAt.scomp_of_eq (0:ℝ) C (by simp)
    simpa only [add_zero,one_smul] using! W
  have H₂ : HasDerivAt (fun t : ℝ => D.atFrame (-t) v)
      (-((2*Complex.I/(ħ:ℂ)) • Jv)) 0 := by
    have N : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0:ℝ)).neg
    have H := (show HasDerivAt (fun t : ℝ => D.atFrame t v) ((2*Complex.I/(ħ:ℂ)) • Jv) 0 from J)
      |>.scomp_of_eq (0:ℝ) N (by simp)
    simpa only [neg_zero,id_eq,neg_smul,one_smul] using! H
  have W := H₁.smul H₂
  have K : HasDerivAt (fun t : ℝ => D.atFrame (-t) (φ (x+t) • v))
      (-(φ x • ((2*Complex.I/(ħ:ℂ)) • Jv))+deriv φ x • v) 0 := by
    simp_rw [map_smul]
    have E := W
    simp only [add_zero,neg_zero,D.phase_zero, smul_neg] at E
    simpa only [add_comm] using! E
  rw [K.deriv, auxiliaryMomentumRepresentative, (φD.hasDerivAt.smul_const v).deriv,
    smul_add, smul_neg, smul_smul, smul_smul, smul_smul, sub_eq_add_neg, add_comm]
  have U : (ħ:ℂ)≠0 := by exact_mod_cast hħ
  have P : (-Complex.I*(ħ:ℂ))*φ x*(2*Complex.I/(ħ:ℂ)) = 2*φ x := by
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [P,smul_smul]

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.original_differential_constraint_is_radial_momentum_minus_two_charge
