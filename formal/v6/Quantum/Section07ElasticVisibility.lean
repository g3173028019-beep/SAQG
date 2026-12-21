import Quantum.Section07MeasuredGround
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Original §7.5: the loss of elastic survival probability is quadratic
with coefficient the actual variance of the generator. A bounded
self-adjoint resolved turn on a Hilbert space suffices. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Topology
open Filter Complex NormedSpace InnerProductSpace
namespace SAQG.Quantum.Section07

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def actualSignedTurn (G : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  exp (t • (I • G))

theorem actual_signed_turn_unitary (G : E →L[ℂ] E) (hG : IsSelfAdjoint G) (t : ℝ) :
    actualSignedTurn G t ∈ unitary (E →L[ℂ] E) := by
  unfold actualSignedTurn
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  change star (t • (I • G)) = -(t • (I • G))
  rw [star_smul, star_smul, hG.star_eq, star_trivial, (show star I = -I from Complex.conj_I), neg_smul, smul_neg]

theorem actual_signed_turn_zero_derivative (G : E →L[ℂ] E) (Ω : E) :
    HasDerivAt (fun t => actualSignedTurn G t Ω) (I • G Ω) 0 := by
  let A := I • G
  let L : (E →L[ℂ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℂ E Ω).restrictScalars ℝ
  have hA : HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
    simpa using (hasDerivAt_exp_smul_const (𝕂:=ℝ) A (0:ℝ))
  exact L.hasFDerivAt.comp_hasDerivAt (0:ℝ) hA

omit [CompleteSpace E] in
theorem actual_elastic_rejection_identity (Ω f : E) (hΩ : ‖Ω‖=1) :
    ‖f‖^2-‖⟪Ω,f⟫_ℂ‖^2 = ‖rejectedGroundProjection Ω f‖^2 := by
  let q := rejectedGroundProjection Ω f
  let a := ⟪Ω,f⟫_ℂ
  have hq : ⟪Ω,q⟫_ℂ=0 := by
    change ⟪Ω,rejectedGroundProjection Ω f⟫_ℂ=0
    rw [rejected_ground_projection_apply,inner_sub_right,inner_smul_right,
      ground_expectation_one Ω hΩ,mul_one,sub_self]
  have hsum : a • Ω + q = f := by
    change a • Ω + rejectedGroundProjection Ω f = f
    rw [rejected_ground_projection_apply]
    change a • Ω + (f-a • Ω)=f
    abel
  have hperp : ⟪a • Ω,q⟫_ℂ=0 := by rw [inner_smul_left,hq,mul_zero]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp
  rw [hsum,norm_smul,hΩ,mul_one] at hpy
  linarith only [hpy]

theorem original_actual_elastic_visibility (G : E →L[ℂ] E) (hG : IsSelfAdjoint G)
    (Ω : E) (hΩ : ‖Ω‖=1) :
    Tendsto (fun t : ℝ => (1-‖⟪Ω,actualSignedTurn G t Ω⟫_ℂ‖^2)/t^2)
      (𝓝[≠] 0)
      (𝓝 (‖centeredObservable G.toLinearMap (measuredExpectation G.toLinearMap Ω) Ω‖^2)) := by
  let Q := ((ContinuousLinearMap.id ℂ E) - rankOne ℂ Ω Ω)
  have hQ (f : E) : Q f = rejectedGroundProjection Ω f := rfl
  have hzero : Q (actualSignedTurn G 0 Ω)=0 := by
    rw [hQ,actualSignedTurn,zero_smul,NormedSpace.exp_zero]
    change rejectedGroundProjection Ω Ω=0
    rw [rejected_ground_projection_apply,ground_expectation_one Ω hΩ,one_smul,sub_self]
  have h := (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (actual_signed_turn_zero_derivative G Ω)
  change HasDerivAt (fun t => Q (actualSignedTurn G t Ω)) (Q (I • G Ω)) 0 at h
  have hSlope := h.tendsto_slope_zero
  simp only [zero_add,hzero,sub_zero] at hSlope
  have hPow := hSlope.norm.pow 2
  have hmatch : ‖Q (I • G Ω)‖^2 =
      ‖centeredObservable G.toLinearMap (measuredExpectation G.toLinearMap Ω) Ω‖^2 := by
    rw [map_smul,norm_smul,Complex.norm_I,one_mul,hQ,rejected_ground_projection_apply]
    congr 2
    change G Ω-⟪Ω,G Ω⟫_ℂ • Ω=
      G Ω-(measuredExpectation G.toLinearMap Ω : ℂ) • Ω
    congr 2
    apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    · rw [Complex.ofReal_im]
      exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hG).im_inner_self_apply Ω
  rw [hmatch] at hPow
  apply hPow.congr
  intro t
  change ‖t⁻¹ • Q (actualSignedTurn G t Ω)‖^2=
    (1-‖⟪Ω,actualSignedTurn G t Ω⟫_ℂ‖^2)/t^2
  have hn : ‖actualSignedTurn G t Ω‖=1 :=
    (ContinuousLinearMap.norm_map_of_mem_unitary (actual_signed_turn_unitary G hG t) Ω).trans hΩ
  have hreject := actual_elastic_rejection_identity Ω (actualSignedTurn G t Ω) hΩ
  rw [hn,one_pow,←hQ] at hreject
  rw [hreject,norm_smul,Real.norm_eq_abs,abs_inv,mul_pow,inv_pow,sq_abs,div_eq_mul_inv,mul_comm]

#print axioms actual_signed_turn_unitary
#print axioms actual_elastic_rejection_identity
#print axioms original_actual_elastic_visibility
end SAQG.Quantum.Section07
