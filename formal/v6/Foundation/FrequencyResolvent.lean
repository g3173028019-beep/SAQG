import Foundation.AreaHilbert
import Foundation.ContactResolvent
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# Actual unbounded multiplication domain and its full inverse

Frequency representation: the shifted free dilation energy is
m(ξ) = λ ξ² + δ. The graph is a submodule of L² × L² formed by the
literal a.e. relation g(ξ) = m(ξ) f(ξ); it is not an arbitrary abstract
equivalence. Its inverse is bounded multiplication by 1/m.
-/

set_option autoImplicit false
namespace SAQG.Foundation.FrequencyResolvent
open MeasureTheory Filter
open AreaHilbert

noncomputable def frequencyWeight (lam d t : ℝ) : ℝ := lam*t^2+d
noncomputable def complexWeight (lam d t : ℝ) : ℂ := frequencyWeight lam d t

theorem frequencyWeight_ge_gap {lam d : ℝ} (hl : 0 ≤ lam) (t : ℝ) :
    d ≤ frequencyWeight lam d t := le_add_of_nonneg_left (mul_nonneg hl (sq_nonneg _))

theorem complexWeight_ne_zero {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) (t : ℝ) :
    complexWeight lam d t ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (hd.trans_le (frequencyWeight_ge_gap hl t)).ne'

/-- Intrinsic graph description of the maximal a.e. multiplication
domain in frequency L². Both vector components are genuine L² classes. -/
noncomputable def graph (lam d : ℝ) : Submodule ℂ (LogL2 × LogL2) where
  carrier := {z | ∀ᵐ t : ℝ ∂volume, z.2 t = complexWeight lam d t * z.1 t}
  zero_mem' := by
    change ∀ᵐ t : ℝ ∂volume, (0 : LogL2) t = complexWeight lam d t * (0 : LogL2) t
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with t ht
    rw [ht]
    simp
  add_mem' := by
    rintro ⟨f1,g1⟩ ⟨f2,g2⟩ k1 k2
    change ∀ᵐ t : ℝ ∂volume, (g1+g2) t = complexWeight lam d t * (f1+f2) t
    change ∀ᵐ t : ℝ ∂volume, g1 t = complexWeight lam d t * f1 t at k1
    change ∀ᵐ t : ℝ ∂volume, g2 t = complexWeight lam d t * f2 t at k2
    filter_upwards [k1,k2,Lp.coeFn_add f1 f2,Lp.coeFn_add g1 g2] with t h1 h2 hf hg
    rw [hf,hg]
    change g1 t + g2 t = complexWeight lam d t * (f1 t+f2 t)
    rw [h1,h2]
    ring
  smul_mem' := by
    rintro c ⟨f,g⟩ h
    change ∀ᵐ t : ℝ ∂volume, (c • g) t = complexWeight lam d t * (c • f) t
    change ∀ᵐ t : ℝ ∂volume, g t = complexWeight lam d t * f t at h
    filter_upwards [h,Lp.coeFn_smul c f,Lp.coeFn_smul c g] with t ht hf hg
    rw [hf,hg]
    change c*g t = complexWeight lam d t * (c*f t)
    rw [ht]
    ring

noncomputable def input (lam d : ℝ) : graph lam d →ₗ[ℂ] LogL2 :=
  (LinearMap.fst ℂ _ _).comp (graph lam d).subtype

noncomputable def image (lam d : ℝ) : graph lam d →ₗ[ℂ] LogL2 :=
  (LinearMap.snd ℂ _ _).comp (graph lam d).subtype

theorem graph_eval {lam d : ℝ} (z : graph lam d) :
    ∀ᵐ t : ℝ ∂volume, image lam d z t = complexWeight lam d t * input lam d z t :=
  z.property

theorem inverseWeight_bound {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) (t : ℝ) :
    ‖(complexWeight lam d t)⁻¹‖ ≤ d⁻¹ := by
  have ht := hd.trans_le (frequencyWeight_ge_gap hl t)
  rw [norm_inv, complexWeight, Complex.norm_real, Real.norm_of_nonneg ht.le]
  exact inv_anti₀ hd (frequencyWeight_ge_gap hl t)

theorem inverseWeight_memLp {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) (g : LogL2) :
    MemLp (fun t => (complexWeight lam d t)⁻¹ * g t) 2 volume := by
  have hc : Continuous (complexWeight lam d) := by
    unfold complexWeight frequencyWeight
    fun_prop
  have hi := hc.inv₀ (complexWeight_ne_zero hl hd)
  refine (Lp.memLp g).of_le_mul (c := d⁻¹)
    (hi.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards with t
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (inverseWeight_bound hl hd t) (norm_nonneg _)

noncomputable def inverseImage {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) (g : LogL2) :
    graph lam d := by
  let hm := inverseWeight_memLp hl hd g
  refine ⟨⟨hm.toLp _,g⟩,?_⟩
  change ∀ᵐ t : ℝ ∂volume, g t = complexWeight lam d t * hm.toLp _ t
  filter_upwards [hm.coeFn_toLp] with t ht
  rw [ht, ← mul_assoc, mul_inv_cancel₀ (complexWeight_ne_zero hl hd t), one_mul]

theorem image_bijective {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) :
    Function.Bijective (image lam d) := by
  constructor
  · intro z w hw
    have hI : input lam d z = input lam d w := by
      apply Lp.ext
      filter_upwards [graph_eval z,graph_eval w] with t hz hwa
      rw [hw,hwa] at hz
      exact mul_left_cancel₀ (complexWeight_ne_zero hl hd t) hz.symm
    apply Subtype.ext
    exact Prod.ext hI hw
  · intro g
    exact ⟨inverseImage hl hd g,rfl⟩

theorem input_injective (lam d : ℝ) : Function.Injective (input lam d) := by
  intro z w hw
  have he : image lam d z = image lam d w := by
    apply Lp.ext
    filter_upwards [graph_eval z,graph_eval w] with t hz hwa
    rw [hz,hwa,hw]
  apply Subtype.ext
  exact Prod.ext hw he

noncomputable def shiftedOperator {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) :
    graph lam d ≃ₗ[ℂ] LogL2 := LinearEquiv.ofBijective (image lam d) (image_bijective hl hd)

/-- The actual inverse's domain embedding is the expected multiplication
of an arbitrary L² vector, a.e. at the continuum frequency. -/
theorem shiftedOperator_inverse_formula {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) (g : LogL2) :
    input lam d ((shiftedOperator hl hd).symm g) =ᵐ[volume]
      fun t => (complexWeight lam d t)⁻¹ * g t := by
  have he : (shiftedOperator hl hd).symm g = inverseImage hl hd g := by
    apply (shiftedOperator hl hd).injective
    rw [(shiftedOperator hl hd).apply_symm_apply]
    rfl
  rw [he]
  exact (inverseWeight_memLp hl hd g).coeFn_toLp

/-- Instantiated unbounded operator under the original kernel's spectral
identification, which is *not* silently assumed as a fact about χ. -/
theorem actual_multiplication_rankOne {lam d s w J : ℝ}
    (hl : 0 ≤ lam) (hd : 0 < d) (chi : LogL2) (hc : chi ≠ 0)
    (hk : inner ℂ chi (input lam d ((shiftedOperator hl hd).symm chi)) =
      (ContactAnalysis.physicalGapKernel lam d s w : ℂ)) :
    (∃ ψ : graph lam d, ψ ≠ 0 ∧ image lam d ψ =
      (J : ℂ) • InnerProductSpace.rankOne ℂ chi chi (input lam d ψ)) ↔
      1 = J*ContactAnalysis.physicalGapKernel lam d s w :=
  ContactAnalysis.hilbert_eigen_from_kernel_identity (shiftedOperator hl hd) (input lam d)
    chi lam d s w J hc hk

end SAQG.Foundation.FrequencyResolvent
