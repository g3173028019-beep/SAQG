import Quantum.Section07GroundProjection
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp

/-! §7 nondegenerate actual guide ground ray. Centering and variance
are derived from its physical lever, and in the finite-dimensional
case the excited-block form bound follows from the measured gap and
the operator norm. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace
namespace SAQG.Quantum.Section07
open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def chosenGroundProjection (Ω : E) : E→ₗ[ℂ]E := (rankOne ℂ Ω Ω).toLinearMap

def rejectedGroundProjection (Ω : E) : E→ₗ[ℂ]E := LinearMap.id-chosenGroundProjection Ω

def centeredObservable (A : E→ₗ[ℂ]E) (a : ℝ) : E→ₗ[ℂ]E :=
  A-(a:ℂ) • LinearMap.id

theorem ground_expectation_one (Ω : E) (hΩ : ‖Ω‖=1) : ⟪Ω,Ω⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K (𝕜:=ℂ),hΩ]
  norm_num

theorem centeredObservable_symmetric (A : E→ₗ[ℂ]E) (hA : A.IsSymmetric) (a : ℝ) :
    (centeredObservable A a).IsSymmetric :=
  hA.sub (LinearMap.IsSymmetric.id.smul (Complex.conj_ofReal _))

theorem chosen_ground_projection_apply (Ω f : E) :
    chosenGroundProjection Ω f=⟪Ω,f⟫_ℂ • Ω := by
  exact rankOne_apply _ _ _

theorem rejected_ground_projection_apply (Ω f : E) :
    rejectedGroundProjection Ω f=f-⟪Ω,f⟫_ℂ • Ω := by
  rw [rejectedGroundProjection,LinearMap.sub_apply,LinearMap.id_apply,chosen_ground_projection_apply]

theorem rejected_ground_projection_symmetric (Ω : E) :
    (rejectedGroundProjection Ω).IsSymmetric := by
  apply LinearMap.IsSymmetric.id.sub
  intro f g
  simp only [chosen_ground_projection_apply,inner_smul_left,inner_smul_right,inner_conj_symm]
  rw [mul_comm]

theorem rejected_ground_projection_idempotent (Ω f : E) (hΩ : ‖Ω‖=1) :
    rejectedGroundProjection Ω (rejectedGroundProjection Ω f)=rejectedGroundProjection Ω f := by
  have he : ⟪Ω,rejectedGroundProjection Ω f⟫_ℂ=0 := by
    rw [rejected_ground_projection_apply,inner_sub_right,inner_smul_right,ground_expectation_one Ω hΩ,
      mul_one,sub_self]
  rw [rejected_ground_projection_apply Ω (rejectedGroundProjection Ω f),he,zero_smul,sub_zero]

theorem original_centered_ground_lever_orthogonal
    (K : E→ₗ[ℂ]E) (hK : K.IsSymmetric) (Ω : E) (hΩ : ‖Ω‖=1) :
    ⟪Ω,centeredObservable K (measuredExpectation K Ω) Ω⟫_ℂ=0 := by
  have hReal : (measuredExpectation K Ω : ℂ)=⟪Ω,K Ω⟫_ℂ := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · change 0=RCLike.im ⟪Ω,K Ω⟫_ℂ
      exact (hK.im_inner_self_apply Ω).symm
  unfold centeredObservable
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,inner_sub_right,
    inner_smul_right,ground_expectation_one Ω hΩ,mul_one,hReal,sub_self]

theorem original_finite_guide_excited_form (A H : E→ₗ[ℂ]E) [FiniteDimensional ℂ E]
    (Δ : ℝ) (hΔ : 0<Δ) (q : E) (hq : Δ*‖q‖^2≤measuredExpectation H q) :
    |measuredExpectation A q|≤‖A.toContinuousLinearMap‖/Δ * measuredExpectation H q := by
  have hNorm : ‖A q‖≤‖A.toContinuousLinearMap‖*‖q‖ :=
    A.toContinuousLinearMap.le_opNorm q
  calc
    _ ≤ ‖⟪q,A q⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖q‖*‖A q‖ := norm_inner_le_norm _ _
    _ ≤ ‖q‖*(‖A.toContinuousLinearMap‖*‖q‖) := mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)
    _ = ‖A.toContinuousLinearMap‖*((Δ*‖q‖^2)/Δ) := by field_simp [hΔ.ne']
    _ ≤ ‖A.toContinuousLinearMap‖*(measuredExpectation H q/Δ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq hΔ.le) (norm_nonneg _)
    _ = _ := by ring

def guideGroundSlotFromRay [FiniteDimensional ℂ E]
    (H K : E→ₗ[ℂ]E) (hH : H.IsSymmetric) (hK : K.IsSymmetric)
    (Ω : E) (hΩ : ‖Ω‖=1) (E₀ Δ : ℝ) (hΔ : 0<Δ)
    (hEigen : H Ω=(E₀:ℂ) • Ω)
    (hGap : ∀ q : E, ⟪Ω,q⟫_ℂ=0 → Δ*‖q‖^2≤measuredExpectation (centeredObservable H E₀) q) :
    let L := centeredObservable K (measuredExpectation K Ω)
    GroundSlot (E:=E) Δ ‖L Ω‖ (‖L.toContinuousLinearMap‖/Δ) := by
  dsimp only
  let L := centeredObservable K (measuredExpectation K Ω)
  let G := centeredObservable H E₀
  have hG : G Ω=0 := by
    change H Ω-(E₀:ℂ) • Ω=0
    rw [hEigen,sub_self]
  have hLor : ⟪Ω,L Ω⟫_ℂ=0 := original_centered_ground_lever_orthogonal K hK Ω hΩ
  have hRay (g : E) (hg : rejectedGroundProjection Ω g=0) : g=⟪Ω,g⟫_ℂ • Ω := by
    rw [rejected_ground_projection_apply,sub_eq_zero] at hg
    exact hg
  have hOrth (q : E) (hq : rejectedGroundProjection Ω q=q) : ⟪Ω,q⟫_ℂ=0 := by
    have he : ⟪Ω,q⟫_ℂ • Ω=0 := by
      rw [rejected_ground_projection_apply,sub_eq_self] at hq
      exact hq
    have un : Ω≠0 := by
      intro e
      rw [e,norm_zero] at hΩ
      exact zero_ne_one hΩ
    exact (smul_eq_zero.mp he).resolve_right un
  refine {
    Q := rejectedGroundProjection Ω
    excessEnergy := G
    meanSubtractedLever := L
    Q_symmetric := rejected_ground_projection_symmetric Ω
    Q_idempotent := fun f=>rejected_ground_projection_idempotent Ω f hΩ
    energy_symmetric := centeredObservable_symmetric H hH E₀
    lever_symmetric := centeredObservable_symmetric K hK _
    energy_ground := ?_
    energy_gap := ?_
    lever_ground_centered := ?_
    lever_ground_fluctuation := ?_
    lever_excited_form := ?_ }
  · intro g hg
    have he := hRay g hg
    conv_lhs => rw [he,map_smul,hG,smul_zero]
  · exact fun q hq => hGap q (hOrth q hq)
  · intro g hg
    let c := ⟪Ω,g⟫_ℂ
    have he : g=c • Ω := hRay g hg
    change (⟪g,L g⟫_ℂ).re=0
    calc
      _ = (⟪c • Ω,L (c • Ω)⟫_ℂ).re := by rw [←he]
      _ = 0 := by rw [map_smul,inner_smul_left,inner_smul_right,hLor,mul_zero,mul_zero,Complex.zero_re]
  · intro g hg
    let c := ⟪Ω,g⟫_ℂ
    have he : g=c • Ω := hRay g hg
    apply le_of_eq
    calc
      ‖L g‖ = ‖L (c • Ω)‖ := by rw [←he]
      _ = ‖L Ω‖*‖c • Ω‖ := by rw [map_smul,norm_smul,norm_smul,hΩ,mul_one,mul_comm]
      _ = ‖L Ω‖*‖g‖ := by rw [←he]
  · exact fun q hq=>original_finite_guide_excited_form L G Δ hΔ q (hGap q (hOrth q hq))

#print axioms original_centered_ground_lever_orthogonal
#print axioms original_finite_guide_excited_form
#print axioms guideGroundSlotFromRay
end SAQG.Quantum.Section07
