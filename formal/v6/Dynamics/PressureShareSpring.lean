import Dynamics.Shear
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.Analysis.Normed.Operator.Basic

/-! Positive oscillators at the actual two measured comparison outputs.
The unsplit spring form is controlled by its closed multiplication graph
even when a separate local constant term would be infinite. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open MeasureTheory Set Filter
open scoped ENNReal
set_option maxHeartbeats 1200000

abbrev SpringLp (P : PositiveShearMeasure) := Lp ℝ 2 P.mu

private theorem spring_inverse_pointwise_bound (P : PositiveShearMeasure) (g : SpringLp P) :
    ∀ᵐ s ∂P.mu, ‖(Real.sqrt s)⁻¹*g s‖ ≤
      (Real.sqrt P.minGap)⁻¹ * ‖g s‖ := by
  filter_upwards [P.gap] with s hs
  rw [norm_mul,Real.norm_eq_abs ((Real.sqrt s)⁻¹),abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg s))]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.sqrt_pos.2 P.gap_pos) (Real.sqrt_le_sqrt hs)) (norm_nonneg _)

private theorem spring_inverse_memLp (P : PositiveShearMeasure) (g : SpringLp P) :
    MemLp (fun s => (Real.sqrt s)⁻¹*g s) 2 P.mu := by
  apply MemLp.of_le_mul (Lp.memLp g)
  · exact ((measurable_id.sqrt.inv).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
  · exact spring_inverse_pointwise_bound P g

private def springInverseMulLinear (P : PositiveShearMeasure) : SpringLp P →ₗ[ℝ] SpringLp P where
  toFun g := (spring_inverse_memLp P g).toLp _
  map_add' g h := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (spring_inverse_memLp P (g+h)),
      MemLp.coeFn_toLp (spring_inverse_memLp P g),MemLp.coeFn_toLp (spring_inverse_memLp P h),
      Lp.coeFn_add g h,Lp.coeFn_add ((spring_inverse_memLp P g).toLp _)
        ((spring_inverse_memLp P h).toLp _)] with s ht hg hh hAdd hAdd'
    rw [ht,hAdd,hAdd',Pi.add_apply,Pi.add_apply,hg,hh,mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (spring_inverse_memLp P (c • g)),
      MemLp.coeFn_toLp (spring_inverse_memLp P g),Lp.coeFn_smul c g,
      Lp.coeFn_smul c ((spring_inverse_memLp P g).toLp _)] with s ht hg h1 h2
    simp only [RingHom.id_apply] at h2 ⊢
    rw [ht,h2,h1,Pi.smul_apply,Pi.smul_apply,hg,smul_eq_mul,smul_eq_mul]
    ring

def springInverseMultiplier (P : PositiveShearMeasure) : SpringLp P →L[ℝ] SpringLp P :=
  (springInverseMulLinear P).mkContinuous ((Real.sqrt P.minGap)⁻¹) (fun g => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [MemLp.coeFn_toLp (spring_inverse_memLp P g),
      spring_inverse_pointwise_bound P g] with s he hb
    change ‖((spring_inverse_memLp P g).toLp _) s‖ ≤ _
    rw [he]
    exact hb)

theorem spring_inverse_multiplier_ae (P : PositiveShearMeasure) (g : SpringLp P) :
    ⇑(springInverseMultiplier P g) =ᵐ[P.mu] (fun s => (Real.sqrt s)⁻¹*g s) :=
  MemLp.coeFn_toLp (spring_inverse_memLp P g)

def mountedSpringGraph (P : PositiveShearMeasure) (u : SpringLp P) :
    Set ((ℝ×SpringLp P)×SpringLp P) :=
  { q | ∀ᵐ s ∂P.mu,q.2 s=Real.sqrt s*(q.1.2 s-q.1.1*u s) }

theorem actual_mounted_spring_graph_closed (P : PositiveShearMeasure) (u : SpringLp P) :
    IsClosed (mountedSpringGraph P u) := by
  have E : mountedSpringGraph P u =
      {q : (ℝ×SpringLp P)×SpringLp P | q.1.2=springInverseMultiplier P q.2+q.1.1 • u} := by
    ext q
    change (∀ᵐ s ∂P.mu,q.2 s=Real.sqrt s*(q.1.2 s-q.1.1*u s)) ↔
      q.1.2=springInverseMultiplier P q.2+q.1.1 • u
    constructor
    · intro H
      apply Lp.ext
      filter_upwards [H,P.gap,spring_inverse_multiplier_ae P q.2,Lp.coeFn_smul q.1.1 u,
        Lp.coeFn_add (springInverseMultiplier P q.2) (q.1.1 • u)] with s h hs hi hsc ha
      have hS : Real.sqrt s≠0 := (Real.sqrt_pos.2 (P.gap_pos.trans_le hs)).ne'
      rw [ha,Pi.add_apply,hi,hsc,Pi.smul_apply,smul_eq_mul,h,← mul_assoc,inv_mul_cancel₀ hS,one_mul]
      ring
    · intro H
      have H' : ∀ᵐ s ∂P.mu,q.1.2 s=(springInverseMultiplier P q.2+q.1.1 • u) s := by
        rw [H]
        exact Filter.Eventually.of_forall (fun _ => rfl)
      filter_upwards [H',P.gap,spring_inverse_multiplier_ae P q.2,Lp.coeFn_smul q.1.1 u,
        Lp.coeFn_add (springInverseMultiplier P q.2) (q.1.1 • u)] with s h hs hi hsc ha
      have hS : Real.sqrt s≠0 := (Real.sqrt_pos.2 (P.gap_pos.trans_le hs)).ne'
      rw [h,ha,Pi.add_apply,hi,hsc,Pi.smul_apply,smul_eq_mul,add_sub_cancel_right,
        ← mul_assoc,mul_inv_cancel₀ hS,one_mul]
  rw [E]
  apply isClosed_eq
  · fun_prop
  · fun_prop

def heldOscillatorAction (P : PositiveShearMeasure) (z h : ℝ) (Y : ℝ→ℝ) :=
  ∫ s,(z*(Y s)^2+s*(Y s-h)^2)/2 ∂P.mu

theorem actual_positive_oscillator_minimum (P : PositiveShearMeasure) (z h : ℝ) (hz : 0≤z) :
    let Y₀ := fun s => h+transverseAt z h s
    heldOscillatorAction P z h Y₀=z*P.response z*h^2/2 ∧
    ∀ Y : ℝ→ℝ, Integrable (fun s => z*(Y s)^2+s*(Y s-h)^2) P.mu →
      heldOscillatorAction P z h Y₀ ≤ heldOscillatorAction P z h Y := by
  intro Y₀
  have E (Y : ℝ→ℝ) :
      heldOscillatorAction P z h Y=P.action z h (fun s => Y s-h)/2 := by
    unfold heldOscillatorAction PositiveShearMeasure.action
    rw [← integral_div]
    apply integral_congr_ae (Filter.Eventually.of_forall _)
    intro s
    unfold heldLocal
    ring
  have H : heldOscillatorAction P z h Y₀=z*P.response z*h^2/2 := by
    rw [E]
    have hh : (fun s => Y₀ s-h)=transverseAt z h := by
      funext s
      unfold Y₀
      ring
    rw [hh,optimal_action P z h hz]
  refine ⟨H,fun Y hY => ?_⟩
  rw [H,E]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply optimal_preparation P z h hz
  apply hY.congr
  exact Filter.Eventually.of_forall (fun s => by unfold heldLocal; ring)

#print axioms actual_mounted_spring_graph_closed
#print axioms actual_positive_oscillator_minimum
end SAQG.Full.Dynamics.PressureShare
