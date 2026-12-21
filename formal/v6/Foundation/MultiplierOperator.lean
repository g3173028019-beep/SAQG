import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! An unbounded multiplication graph with exact maximal domain,
using only genuine Hilbert classes. Closedness is verified using a
bounded complex shift rather than assumed from a formal symbol. -/
set_option autoImplicit false
namespace SAQG.Foundation.MultiplierOperator
open MeasureTheory Filter Set
open scoped ENNReal
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
noncomputable abbrev L2C (μ : Measure X) := Lp ℂ 2 μ

theorem mul_mem {b : X → ℂ} (hb : Measurable b) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B)
    (f : L2C μ) : MemLp (fun x => b x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (c := B) (hb.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall (fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)))

noncomputable def mulMap {b : X → ℂ} (hb : Measurable b) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B) :
    L2C μ →ₗ[ℂ] L2C μ where
  toFun f := (mul_mem hb hB f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(mul_mem hb hB (f+g)).coeFn_toLp,(mul_mem hb hB f).coeFn_toLp,
      (mul_mem hb hB g).coeFn_toLp,Lp.coeFn_add f g,Lp.coeFn_add
        ((mul_mem hb hB f).toLp _) ((mul_mem hb hB g).toLp _)] with x hfg hf hg ha hs
    change (mul_mem hb hB (f+g)).toLp _ x =
      (((mul_mem hb hB f).toLp _) + ((mul_mem hb hB g).toLp _)) x
    rw [hfg,hs]
    change b x * (f+g) x = (mul_mem hb hB f).toLp _ x + (mul_mem hb hB g).toLp _ x
    rw [hf,hg,ha]
    exact mul_add ..
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(mul_mem hb hB (c • f)).coeFn_toLp,(mul_mem hb hB f).coeFn_toLp,
      Lp.coeFn_smul c f,Lp.coeFn_smul c ((mul_mem hb hB f).toLp _)] with x hcf hf ha hs
    change (mul_mem hb hB (c • f)).toLp _ x = (c • (mul_mem hb hB f).toLp _) x
    rw [hcf,hs]
    change b x * (c • f) x = c * (mul_mem hb hB f).toLp _ x
    rw [hf,ha]
    change b x * (c * f x) = c * (b x * f x)
    ring

noncomputable def boundedMul {b : X → ℂ} (hb : Measurable b) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B) :
    L2C μ →L[ℂ] L2C μ :=
  LinearMap.mkContinuous (mulMap hb hB) B (fun f => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(mul_mem hb hB f).coeFn_toLp] with x hx
    change ‖(mul_mem hb hB f).toLp _ x‖ ≤ B * ‖f x‖
    rw [hx,norm_mul]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))

theorem boundedMul_coe {b : X → ℂ} (hb : Measurable b) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B)
    (f : L2C μ) : boundedMul hb hB f =ᵐ[μ] fun x => b x * f x :=
  (mul_mem hb hB f).coeFn_toLp

noncomputable def graph (b : X → ℂ) : Submodule ℂ (L2C μ × L2C μ) where
  carrier := {z | ∀ᵐ x ∂μ, z.2 x = b x * z.1 x}
  zero_mem' := by
    change ∀ᵐ x ∂μ, (0 : L2C μ) x = b x * (0 : L2C μ) x
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [hx]; simp
  add_mem' := by
    rintro ⟨f₁,g₁⟩ ⟨f₂,g₂⟩ h₁ h₂
    change ∀ᵐ x ∂μ, (g₁+g₂) x = b x * (f₁+f₂) x
    change ∀ᵐ x ∂μ, g₁ x = b x*f₁ x at h₁
    change ∀ᵐ x ∂μ, g₂ x = b x*f₂ x at h₂
    filter_upwards [h₁,h₂,Lp.coeFn_add f₁ f₂,Lp.coeFn_add g₁ g₂] with x ha hb hf hg
    rw [hf,hg]
    change g₁ x + g₂ x = b x * (f₁ x + f₂ x)
    rw [ha,hb]; ring
  smul_mem' := by
    rintro c ⟨f,g⟩ h
    change ∀ᵐ x ∂μ, (c • g) x = b x * (c • f) x
    change ∀ᵐ x ∂μ, g x = b x*f x at h
    filter_upwards [h,Lp.coeFn_smul c f,Lp.coeFn_smul c g] with x ha hf hg
    rw [hf,hg]
    change c*g x = b x * (c*f x)
    rw [ha]; ring

theorem graph_described_as_level (b : X → ℂ) (a : ℂ)
    (hn : ∀ x, b x + a ≠ 0) (hh : Measurable (fun x => (b x + a)⁻¹))
    {B : ℝ} (hB : ∀ x, ‖(b x+a)⁻¹‖ ≤ B) (z : L2C μ × L2C μ) :
    z ∈ graph (μ := μ) b ↔ boundedMul hh hB (z.2 + a • z.1) = z.1 := by
  change (∀ᵐ x ∂μ, z.2 x = b x * z.1 x) ↔ _
  constructor
  · intro hz
    apply Lp.ext
    filter_upwards [hz,boundedMul_coe hh hB (z.2+a • z.1),Lp.coeFn_add z.2 (a • z.1),
      Lp.coeFn_smul a z.1] with x h hM hA hS
    rw [hM,hA]
    change (b x+a)⁻¹ * (z.2 x + (a • z.1) x) = z.1 x
    rw [hS,h]
    change (b x+a)⁻¹ * (b x*z.1 x + a*z.1 x) = z.1 x
    rw [← add_mul, ← mul_assoc, inv_mul_cancel₀ (hn _),one_mul]
  · intro h
    filter_upwards [boundedMul_coe hh hB (z.2+a • z.1),Lp.coeFn_add z.2 (a • z.1),
      Lp.coeFn_smul a z.1] with x hM hA hS
    rw [h,hA] at hM
    change z.1 x = (b x+a)⁻¹ * (z.2 x + (a • z.1) x) at hM
    rw [hS] at hM
    change z.1 x = (b x+a)⁻¹ * (z.2 x + a*z.1 x) at hM
    have he := congrArg (fun c : ℂ => (b x+a)*c) hM
    change (b x+a)*z.1 x = (b x+a)*((b x+a)⁻¹*(z.2 x+a*z.1 x)) at he
    rw [← mul_assoc, mul_inv_cancel₀ (hn _),one_mul,add_mul] at he
    exact (add_right_cancel he).symm

theorem graph_isClosed (b : X → ℝ) (hb : Measurable b) :
    IsClosed (graph (μ := μ) (fun x => (b x : ℂ)) : Set (L2C μ × L2C μ)) := by
  let a : ℂ := Complex.I
  have hn (x : X) : (b x : ℂ)+a ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [a] at hi
  have hB (x : X) : ‖((b x : ℂ)+a)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    have hi : 1 ≤ ‖(b x : ℂ)+a‖ := by
      simpa [a] using Complex.abs_im_le_norm ((b x : ℂ)+a)
    exact inv_le_one_of_one_le₀ hi
  have hh : Measurable (fun x => ((b x : ℂ)+a)⁻¹) :=
    ((Complex.continuous_ofReal.measurable.comp hb).add measurable_const).inv
  have he : (graph (μ := μ) (fun x => (b x : ℂ)) : Set (L2C μ × L2C μ)) =
      {z | boundedMul hh hB (z.2 + a • z.1) = z.1} :=
    Set.ext (graph_described_as_level _ a hn hh hB)
  rw [he]
  have hs : Continuous (fun z : L2C μ × L2C μ => a • z.1) := by
    exact (continuous_const : Continuous (fun _ : L2C μ × L2C μ => a)).smul continuous_fst
  exact isClosed_eq ((boundedMul hh hB).continuous.comp (continuous_snd.add hs)) continuous_fst

end SAQG.Foundation.MultiplierOperator
