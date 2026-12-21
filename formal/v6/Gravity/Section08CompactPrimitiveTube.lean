import Gravity.Section08WideMetricPathError
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform short-tube controls are extracted from the actual physical fields
on a compact position/time window. No uniform path or energy estimated is
taken as an input. Outside the control window a smooth clipping map is used
only to meet the global parameter representation of UniformChart. -/
namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set Filter Metric GeodesicBVP GeodesicParamJet
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem actual_smooth_ball_clip (r R : ℝ) (hr : r<R) (hR : 0≤R) :
    ∃ f : X→X, ContDiff ℝ ∞ f ∧ (∀ x, ‖f x‖≤R) ∧ (∀ x, ‖x‖≤r→f x=x) := by
  obtain ⟨φ,hφ,hI,hS,hOne⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    (isOpen_ball (x:=(0:X)) (ε:=R)) (isClosed_closedBall (x:=(0:X)) (ε:=r))
    (closedBall_subset_ball hr)
  refine ⟨fun x=>φ x • x,hφ.smul contDiff_id,?_,?_⟩
  · intro x
    change ‖φ x • x‖≤R
    have H : φ x∈Icc (0:ℝ) 1 := hI (mem_range_self x)
    by_cases hx : x∈ball (0:X) R
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg H.1]
      exact (mul_le_of_le_one_left (norm_nonneg x) H.2).trans
        ((mem_ball_zero_iff.mp hx).le)
    · have HZ : φ x=0 := by
        have J : x∉Function.support φ := by rw [hS]; exact hx
        simpa [Function.mem_support] using J
      rw [HZ,zero_smul,norm_zero]
      exact hR
  · intro x hx
    change φ x • x=x
    rw [(hOne x).mp (mem_closedBall_zero_iff.mpr hx),one_smul]

theorem actual_compact_chart_spatial_bounds (f : ℝ×E→F) (cf : ContDiff ℝ 1 f)
    (T X : ℝ) :
    ∃ K L : ℝ, 0≤K ∧ 0≤L ∧
      (∀ t x, |t|≤T → ‖x‖≤X → ‖f (t,x)‖≤K) ∧
      (∀ t x y, |t|≤T → ‖x‖≤X → ‖y‖≤X → ‖f (t,x)-f (t,y)‖≤L*‖x-y‖) := by
  let B := closedBall (0:ℝ) T ×ˢ closedBall (0:E) X
  have cB : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have cd : Continuous (fderiv ℝ f) := (contDiff_one_iff_fderiv.mp cf).2
  obtain ⟨K,hK⟩ := cB.bddAbove_image cf.continuous.norm.continuousOn
  obtain ⟨L,hL⟩ := cB.bddAbove_image cd.norm.continuousOn
  let K₀ := max K 0
  let L₀ := max L 0
  have mem (t : ℝ) (x : E) (ht : |t|≤T) (hx : ‖x‖≤X) : (t,x)∈B :=
    ⟨mem_closedBall_zero_iff.mpr (by simpa [Real.norm_eq_abs] using ht),
      mem_closedBall_zero_iff.mpr hx⟩
  refine ⟨K₀,L₀,le_max_right _ _,le_max_right _ _,?_,?_⟩
  · intro t x ht hx
    exact (hK (mem_image_of_mem _ (mem t x ht hx))).trans (le_max_left _ _)
  · intro t x y ht hx hy
    let H : E→L[ℝ] ℝ×E := ContinuousLinearMap.inr ℝ ℝ E
    have hn (d : E) : ‖H d‖ = ‖d‖ := by simp [H,Prod.norm_def]
    have dH (z : E) : HasFDerivAt (fun q : E => (t,q)) H z := by
      have h := H.hasFDerivAt (x:=z)
      have h' := h.const_add (t,0)
      simpa [H,Prod.mk_add_mk] using h'
    have df (z : E) : HasFDerivAt (fun q : E=>f (t,q)) ((fderiv ℝ f (t,z)).comp H) z :=
      (cf.differentiable (by norm_num) (t,z)).hasFDerivAt.comp z (dH z)
    apply (convex_closedBall (0:E) X).norm_image_sub_le_of_norm_fderiv_le
      (f := fun z=>f (t,z)) (fun z _ => (df z).differentiableAt) _ (by exact mem_closedBall_zero_iff.mpr hy)
      (by exact mem_closedBall_zero_iff.mpr hx)
    intro z hz
    rw [(df z).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _)
    intro d
    have J : ‖fderiv ℝ f (t,z)‖≤L₀ :=
      (hL (mem_image_of_mem _ (mem t z ht (mem_closedBall_zero_iff.mp hz)))).trans
        (le_max_left _ _)
    calc
      _ ≤ ‖fderiv ℝ f (t,z)‖*‖H d‖ := (fderiv ℝ f (t,z)).le_opNorm _
      _ ≤ L₀*‖d‖ := by rw [hn]; exact mul_le_mul_of_nonneg_right J (norm_nonneg _)

theorem actual_small_scale_strict_tube (A K L : ℝ) :
    ∃ b : ℝ, 0<b ∧ b≤1 ∧ 2*(b*K)*(A+1)^2<1 ∧
      2*((b^2*L)*(A+1)^2+2*(b*K)*(A+1))<1 := by
  let f : ℝ→ℝ := fun b=>2*(b*K)*(A+1)^2
  let g : ℝ→ℝ := fun b=>2*((b^2*L)*(A+1)^2+2*(b*K)*(A+1))
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have hf : ∀ᶠ b in 𝓝 (0:ℝ), f b<1 := cf.continuousAt.eventually_lt continuousAt_const (by norm_num [f])
  have hg : ∀ᶠ b in 𝓝 (0:ℝ), g b<1 := cg.continuousAt.eventually_lt continuousAt_const (by norm_num [g])
  have hb : ∀ᶠ b in 𝓝 (0:ℝ), b<1 := Iio_mem_nhds zero_lt_one
  have h : ∀ᶠ b in 𝓝 (0:ℝ), b<1 ∧ f b<1 ∧ g b<1 := hb.and (hf.and hg)
  obtain ⟨e,he,hsub⟩ := Metric.mem_nhds_iff.mp
    (show {b | b<1 ∧ f b<1 ∧ g b<1} ∈ 𝓝 0 from h)
  have hh : 0<e/2 := by linarith
  have J : e/2∈ball (0:ℝ) e := mem_ball_zero_iff.mpr (by
    rw [Real.norm_eq_abs,abs_of_pos hh]
    linarith)
  obtain ⟨hb,hf,hg⟩ := hsub J
  exact ⟨e/2,hh,hb.le,hf,hg⟩

#print axioms actual_smooth_ball_clip
#print axioms actual_compact_chart_spatial_bounds
#print axioms actual_small_scale_strict_tube
end
end SAQG.Sections.Gravity.GeodesicRescaled
