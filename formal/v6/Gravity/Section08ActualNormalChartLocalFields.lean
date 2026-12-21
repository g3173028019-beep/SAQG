import Gravity.Section08ActualNormalInverseControl
import Gravity.Section08ActualFiniteTestPartition
import Gravity.Section08ChartedSupportClearance

/-! The original normal comparison has a genuine open chart pair on
a physical ball. Local smooth objects can be extended for the global
Lean calculus without changing the metric/test or chart on their
actual compact working neighborhood. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP
open scoped Topology BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 3300000

theorem original_actual_normal_chart_open_pair
    (γ : Connection Coord) (c : Coord) (r : ℝ) (hr : 0<r) (small : ‖γ‖*r≤1/4) :
    ∃ Ψ : Coord→Coord,
      let U := ball c (r/2)
      let f := quadraticMetricChart γ c
      let V := ball (0:Coord) r∩f ⁻¹' U
      IsOpen V ∧ MapsTo Ψ U V ∧ MapsTo f V U ∧ LeftInvOn f Ψ U ∧ RightInvOn f Ψ V ∧
      ContDiffOn ℝ ∞ Ψ U ∧ ContDiff ℝ ∞ f := by
  obtain ⟨Ψ,_,P,S,_⟩ := original_actual_normal_inverse_on_physical_ball γ c r hr small
  let f := quadraticMetricChart γ c
  let U := ball c (r/2)
  let V := ball (0:Coord) r∩f ⁻¹' U
  have F : ContDiff ℝ ∞ f := quadraticMetricChart_smooth γ c ∞
  refine ⟨Ψ,?_,?_,fun x h=>h.2,fun x h=>(P x (ball_subset_closedBall h)).2,?_,?_,F⟩
  · exact isOpen_ball.inter (isOpen_ball.preimage F.continuous)
  · intro x h
    have y := P x (ball_subset_closedBall h)
    have E : f (Ψ x)=x := y.2
    exact ⟨mem_ball.mpr (by rw [dist_zero_right]; linarith [y.1]),by change f (Ψ x)∈U; rwa [E]⟩
  · intro x hx
    have hU : f x∈U := hx.2
    have p := P (f x) (ball_subset_closedBall hU)
    have k : ‖Ψ (f x)‖≤r := by linarith [p.1]
    have xNorm : ‖x‖<r := by simpa only [mem_ball,dist_zero_right] using hx.1
    have W := quadraticMetricChart_coLip γ c (Ψ (f x)) x r k xNorm.le
    change (1-‖γ‖*r)*‖Ψ (f x)-x‖≤‖f (Ψ (f x))-f x‖ at W
    have E : f (Ψ (f x))=f x := p.2
    rw [E,sub_self,norm_zero] at W
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right W (by linarith [small])))
  · intro x hx
    exact (S x hx).contDiffWithinAt

theorem original_smooth_local_object_compact_extension
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U K : Set Coord) (openU : IsOpen U) (compact : IsCompact K) (inside : K⊆U)
    (f : Coord→E) (s : ℕ∞ω) (hs : s≤∞) (sm : ContDiffOn ℝ s f U) :
    ∃ F : Coord→E,ContDiff ℝ s F ∧ EqOn F f K ∧ HasCompactSupport F ∧ tsupport F⊆U := by
  obtain ⟨J,fi,i,b,B,bpos,partition⟩ := original_compact_test_smooth_partition
    (fun _ : Unit=>U) (fun _=>openU) K compact (fun x hx=>mem_iUnion.mpr ⟨(),inside hx⟩)
  let f₀ : Fintype J := fi
  let w := fun x=>∑ j : J,b j x
  let F := fun x=>w x • f x
  let D := ⋃ j : J,tsupport (b j)
  have cD : IsCompact D := isCompact_iUnion (fun j=>(B j).2.1)
  have D_U : D⊆U := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact (B j).2.2 hj
  have sF : Function.support F⊆D := by
    intro x hx
    by_contra no
    have zero (j : J) : b j x=0 := image_eq_zero_of_notMem_tsupport (fun h=>no (mem_iUnion.mpr ⟨j,h⟩))
    apply hx
    change (∑ j : J,b j x) • f x=0
    simp only [zero,Finset.sum_const_zero,zero_smul]
  have supp : tsupport F⊆D := cD.isClosed.closure_subset_iff.mpr sF
  refine ⟨F,?_,fun x hx=>by change ((∑ j : J,b j x):ℝ) • f x=f x; rw [partition x hx,one_smul],
    cD.of_isClosed_subset isClosed_closure supp,supp.trans D_U⟩
  have smW : ContDiff ℝ s w := (ContDiff.sum (s:=(Finset.univ : Finset J)) (fun j _=>(B j).1)).of_le hs
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x∈U
  · exact smW.contDiffAt.smul ((sm x h).contDiffAt (openU.mem_nhds h))
  · have E : ∀ᶠ y in 𝓝 x,y∈Dᶜ := cD.isClosed.isOpen_compl.mem_nhds (fun e=>h (D_U e))
    exact contDiffAt_const.congr_of_eventuallyEq (E.mono (fun y hy=>by
      by_contra bad
      exact hy (sF (show F y≠0 from bad))))

theorem original_actual_normal_chart_transports_compact_local_test
    (γ : Connection Coord) (c : Coord) (r : ℝ) (hr : 0<r) (small : ‖γ‖*r≤1/4)
    (u : Coord→ℝ) (sm : ContDiff ℝ ∞ u) (compact : HasCompactSupport u) (inside : tsupport u⊆ball c (r/2)) :
    ∃ (Ψ : Coord→Coord) (w : Coord→ℝ),
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w⊆Ψ '' tsupport u ∧
      (∀ x∈ball c (r/2),quadraticMetricChart γ c (Ψ x)=x) ∧
      (ball c (r/2)).indicator (w ∘ Ψ)=u := by
  obtain ⟨Ψ,op,fwd,rev,left,right,S,F⟩ := original_actual_normal_chart_open_pair γ c r hr small
  let U := ball c (r/2)
  let f := quadraticMetricChart γ c
  let V := ball (0:Coord) r∩f ⁻¹' U
  let w := actualNormalChartTransportTest V f u
  have H := actual_normal_chart_test_transport U V Ψ f op fwd rev left right S.continuousOn F.contDiffOn u sm compact inside
  have H' := actual_chart_test_support_in_true_image U V Ψ f right S.continuousOn u compact inside
  exact ⟨Ψ,w,H.1,H.2.1,H',left,H.2.2.2⟩

#print axioms original_actual_normal_chart_open_pair
#print axioms original_smooth_local_object_compact_extension
#print axioms original_actual_normal_chart_transports_compact_local_test
end
end SAQG.Sections.Gravity.ReggeInterpolation
