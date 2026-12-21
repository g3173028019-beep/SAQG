import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Extension of the finite jets used in the original §27 tensor calculation.
The existing tensor implementation takes globally defined C² representatives.
A local germ is enough, including for a time history known only before a caustic. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric Function
open scoped ContDiff Topology
namespace SAQG.Full.Gravity.ProductScreen

private theorem local_c2_cutoff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} {S : Set E} (hS : S ∈ 𝓝 x) :
    ∃ b : ContDiffBump x, tsupport b ⊆ S := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hS
  let b : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨b,?_⟩
  rw [b.tsupport_eq]
  intro y hy
  exact hb (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by change r/2 < r; linarith))

private theorem c2_cutoff_product {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} {U : Set E} (hU : IsOpen U)
    (f : E→ℝ) (hf : ContDiffOn ℝ 2 f U) (b : ContDiffBump x) (hb : tsupport b ⊆ U) :
    ContDiff ℝ 2 (fun y=>b y*f y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y∈U
  · exact b.contDiff.contDiffAt.mul ((hf y hy).contDiffAt (hU.mem_nhds hy))
  · have hyt : y∉tsupport b := fun h=>hy (hb h)
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hyt] with q hq
    have hzero : b q=0 := by
      by_contra hz
      exact hq (subset_closure (show q∈support b from hz))
    simp [hzero]

/-- A genuine local C² germ can be fed to the existing tensor implementation. -/
theorem actual_pulse_c2_germ_representative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E→ℝ) (x : E) (hf : ContDiffAt ℝ 2 f x) :
    ∃ g : E→ℝ, ContDiff ℝ 2 g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨S,hS,hfS⟩ := hf.contDiffOn (le_refl _) (by norm_num)
  obtain ⟨U,hUS,hU,hx⟩ := _root_.mem_nhds_iff.mp hS
  obtain ⟨b,hb⟩ := local_c2_cutoff (hU.mem_nhds hx)
  refine ⟨fun y=>b y*f y,c2_cutoff_product hU f (hfS.mono hUS) b hb,?_⟩
  filter_upwards [b.eventuallyEq_one] with y hy
  change b y=1 at hy
  simp [hy]

/-- The pure mathematical representative is positive globally, yet agrees
with the physical positive scale or coefficient only locally. No extension
of the field equation past the local pre-caustic interval is asserted. -/
theorem actual_pulse_positive_c2_germ_representative {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E→ℝ) (x : E) (hf : ContDiffAt ℝ 2 f x) (hpos : 0<f x) :
    ∃ g : E→ℝ, (∀ y,0<g y) ∧ ContDiff ℝ 2 g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨S,hS,hfS⟩ := hf.contDiffOn (le_refl _) (by norm_num)
  have hP : {y | 0<f y} ∈ 𝓝 x := hf.continuousAt (Ioi_mem_nhds hpos)
  obtain ⟨U,hUS,hU,hx⟩ := _root_.mem_nhds_iff.mp (inter_mem hS hP)
  obtain ⟨b,hb⟩ := local_c2_cutoff (hU.mem_nhds hx)
  let g : E→ℝ := fun y=>1+b y*(f y-1)
  have hC := c2_cutoff_product hU (fun y=>f y-1)
    ((hfS.mono (hUS.trans inter_subset_left)).sub contDiffOn_const) b hb
  refine ⟨g,?_,contDiff_const.add hC,?_⟩
  · intro y
    by_cases hy : b y=0
    · simp [g,hy]
    · have hyP : 0<f y := (hUS (hb (subset_closure (show y∈support b from hy)))).2
      have hm : 0<b y := lt_of_le_of_ne b.nonneg (Ne.symm hy)
      have H₁ : 0<b y*f y := mul_pos hm hyP
      have H₂ : 0≤1-b y := sub_nonneg.mpr b.le_one
      dsimp only [g]
      linarith only [H₁,H₂]
  · filter_upwards [b.eventuallyEq_one] with y hy
    change b y=1 at hy
    simp [g,hy]

#print axioms actual_pulse_c2_germ_representative
#print axioms actual_pulse_positive_c2_germ_representative
end SAQG.Full.Gravity.ProductScreen
