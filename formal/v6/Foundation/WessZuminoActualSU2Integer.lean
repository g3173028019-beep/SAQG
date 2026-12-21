import Foundation.WessZuminoSU2RegularLocalization
import Foundation.WessZuminoLocalizedInteger

/-! Actual normalized test-form integer on genuine embedded-SU(2)
simplex cells. A compact truncation is derived using the inverse
matrix chart, then removed from the integral by the bump support.
The same test form is used for the entire original signed chain. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

theorem wzActualSU2Family_localizedInteger {ι : Type*} [Fintype ι]
    (U : ι → SmoothSU3 Space3) (hN : ∀ i x, x ∈ wzClosedSimplex3 →
      su3LastColumn ((U i).field x) = su3North)
    (c : ι → ℤ) (O : Set Space3) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ B : Set Space3, IsOpen B ∧ B.Nonempty ∧ B ⊆ O ∧
      ∃ g : Space3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
        Function.support g ⊆ B ∧ (∫ z in B,g z) = 1 ∧
        ∃ m : ℤ, (∑ i,(c i : ℝ)*∫ x in wzClosedSimplex3 ∩ su2RegularChartDomain (U i),
          (fderiv ℝ (su2RegularChartMap (U i)) x).det*g (su2RegularChartMap (U i) x)) =
          (m : ℝ) := by
  classical
  obtain ⟨y,hy,hv⟩ := wzActualSU2Family_commonFiniteRegularFiber U hN O hO hne
  let f i := su2RegularChartMap (U i)
  let D i := su2RegularChartDomain (U i)
  let M := su2StereoInv '' Metric.closedBall y 1
  let K i := wzClosedSimplex3 ∩ (U i).field ⁻¹' M
  let O' := O ∩ Metric.ball y 1
  have hO' : IsOpen O' := hO.inter Metric.isOpen_ball
  have hy' : y ∈ O' := ⟨hy,Metric.mem_ball_self zero_lt_one⟩
  have hBall : IsCompact (Metric.closedBall y 1) := isCompact_closedBall y 1
  have hM : IsCompact M := hBall.image (su2StereoInv_contDiff 0).continuous
  have hK (i : ι) : IsCompact (K i) :=
    wzClosedSimplex3_isCompact.inter_right (hM.isClosed.preimage (U i).smooth.continuous)
  have hD (i : ι) : IsOpen (D i) := su2RegularChartDomain_open (U i)
  have hf (i : ι) : ContDiffOn ℝ 1 (f i) (D i) :=
    (su2RegularChartMap_smooth (U i)).of_le (by decide)
  have hKD (i : ι) : K i ⊆ D i := by
    intro x hx
    obtain ⟨z,_,hz⟩ := hx.2
    change (U i).field x ∈ su2StereoOpen
    rw [← hz]
    exact su2Stereo_mem_open_of_inv z
  have hClose : wzOpenSimplex3 ⊆ wzClosedSimplex3 := fun _ hx => ⟨fun i => (hx.1 i).le,hx.2.le⟩
  have hreg (i : ι) (x : Space3) (hx : x ∈ K i) (he : f i x = y) :
      x ∈ interior (K i) ∧ (fderiv ℝ (f i) x).det ≠ 0 := by
    have hm := su2RegularChartMap_northOn (U i) x (hKD i hx) (hN i x hx.1)
    change su2StereoInv (f i x) = (U i).field x at hm
    rw [he] at hm
    have ⟨hxOpen,hJ⟩ := (hv i).2.1 x hx.1 hm.symm
    refine ⟨?_,hJ⟩
    let A := wzOpenSimplex3 ∩ (D i ∩ f i ⁻¹' Metric.ball y 1)
    have hA : IsOpen A := wzOpenSimplex3_isOpen.inter
      ((hf i).continuousOn.isOpen_inter_preimage (hD i) Metric.isOpen_ball)
    have hxBall : f i x ∈ Metric.ball y 1 := by
      rw [he]
      exact Metric.mem_ball_self zero_lt_one
    have hxA : x ∈ A := ⟨hxOpen,hKD i hx,hxBall⟩
    apply mem_interior_iff_mem_nhds.2
    refine mem_of_superset (hA.mem_nhds hxA) (fun z hz => ?_)
    have hzcl := hClose hz.1
    exact ⟨hzcl,f i z,Metric.ball_subset_closedBall hz.2.2,
      su2RegularChartMap_northOn (U i) z hz.2.1 (hN i z hzcl)⟩
  obtain ⟨B,hB,hyB,hBsub,g,hg,hgc,hgs,hg1,m,hm⟩ :=
    wzCompactRegular_familyWeightedInteger f D K hD hKD hK hf y O' hO' hy' hreg c
  refine ⟨B,hB,⟨y,hyB⟩,hBsub.trans inter_subset_left,g,hg,hgc,hgs,hg1,m,?_⟩
  let Q (i : ι) (x : Space3) := (fderiv ℝ (f i) x).det*g (f i x)
  have hEq (i : ι) : (∫ x in wzClosedSimplex3 ∩ D i,Q i x) = ∫ x in K i,Q i x := by
    have hSet : (wzClosedSimplex3 ∩ D i) ∩ K i = K i :=
      inter_eq_right.mpr (fun _ hx => ⟨hx.1,hKD i hx⟩)
    rw [← hSet,← setIntegral_indicator (hK i).isClosed.measurableSet]
    apply setIntegral_congr_fun (wzClosedSimplex3_isCompact.isClosed.measurableSet.inter (hD i).measurableSet)
    intro x hx
    by_cases hk : x ∈ K i
    · rw [indicator_of_mem hk]
    · have hz : g (f i x) = 0 := by
        by_contra hn
        have hball : f i x ∈ Metric.ball y 1 := (hBsub (hgs hn)).2
        exact hk ⟨hx.1,f i x,Metric.ball_subset_closedBall hball,
          su2RegularChartMap_northOn (U i) x hx.2 (hN i x hx.1)⟩
      rw [indicator_of_notMem hk]
      change (fderiv ℝ (f i) x).det*g (f i x) = 0
      rw [hz,mul_zero]
  change (∑ i,(c i : ℝ)*∫ x in wzClosedSimplex3 ∩ D i,Q i x) = (m : ℝ)
  simp_rw [hEq]
  exact hm

end SAQG.Foundation.WessZumino
