import Dynamics.RingPressure
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! §24 the literal axial length strain, flavor singlet, and proper
circumference derivative. -/
noncomputable section
namespace SAQG.Full.Dynamics.AxialWindow
open Matrix

/-- The third-axis proper-length ratio on the original logarithmic
mode e₂=diag(1,1,-2)/√3; e₁ has identically zero third entry. -/
def thirdAxisLength (L h₂ : ℝ) := L*Real.exp (-h₂/Real.sqrt 3)

theorem original_axis_length_strain (L : ℝ) :
    HasDerivAt (thirdAxisLength L) (-(L/Real.sqrt 3)) 0 := by
  have h : HasDerivAt (fun t : ℝ => (- (id : ℝ→ℝ)) t/Real.sqrt 3) (-1/Real.sqrt 3) 0 :=
    ((hasDerivAt_id (0:ℝ)).neg.div_const (Real.sqrt 3))
  have H := h.exp.const_mul L
  change HasDerivAt (fun t : ℝ => L*Real.exp (-t/Real.sqrt 3)) (-(L/Real.sqrt 3)) 0
  convert H using 1
  · funext y
    simp only [Pi.neg_apply,id_eq]
  · change -(L/Real.sqrt 3)=L*(Real.exp (-(0:ℝ)/Real.sqrt 3)*(-1/Real.sqrt 3))
    simp only [neg_zero,zero_div,Real.exp_zero,one_mul,neg_div,mul_neg,mul_one_div]

/-- Two measured ordered leg coefficients simply multiply the same
traceless flavor product. The common flavor direction is the identity. -/
theorem original_singlet_traceless_cross (a b : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ)
    (ht : T.trace=0) :
    ((a • (1:Matrix (Fin 3) (Fin 3) ℝ))*(b • T)).trace=0 ∧
    ((b • T)*(a • (1:Matrix (Fin 3) (Fin 3) ℝ))).trace=0 := by
  simp only [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,Matrix.trace_smul,ht,smul_zero,and_self]

theorem actual_ring_nullStress_eq_length_deriv (P : PositiveRingHeat) (θ l : ℝ) (hl : 0<l) :
    ringAxialNullStress P θ l = -l*deriv (ringImageEnergy P θ) l := by
  have H := ((hasDerivAt_id l).mul (ringImageEnergy_hasDeriv P θ l hl)).deriv
  unfold ringAxialNullStress ringAxialTension
  change ringImageEnergy P θ l-deriv (id*ringImageEnergy P θ) l=_
  rw [H,(ringImageEnergy_hasDeriv P θ l hl).deriv]
  simp only [id_eq,one_mul]
  ring

theorem product_axial_null_contraction (K : ℝ) (k : ℝ × ℝ)
    (hNull : -k.1^2+k.2^2=0) :
    (-K)*(-k.1^2+k.2^2) = 0 := by rw [hNull,mul_zero]

#print axioms original_axis_length_strain
#print axioms original_singlet_traceless_cross
#print axioms actual_ring_nullStress_eq_length_deriv
#print axioms product_axial_null_contraction
end SAQG.Full.Dynamics.AxialWindow
