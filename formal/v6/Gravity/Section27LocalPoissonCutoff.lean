import Gravity.Section27SeamZeroPeriodization
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Local arbitrary-source Poisson preparation: the two compact
bumps have disjoint supports strictly inside the unit square. The
compensating bump supplies only the global mean condition and changes
nothing on the prescribed smaller open neighborhood. -/
namespace SAQG.Gravity.Section27Fourier
open MeasureTheory Set Filter Metric Function
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000

def chartCenter : Plane := fun _=>1/4
def correctionCenter : Plane := fun _=>3/4

private def cutBump : ContDiffBump chartCenter := ⟨1/32,1/16,by norm_num,by norm_num⟩
private def meanBump : ContDiffBump correctionCenter := ⟨1/32,1/16,by norm_num,by norm_num⟩

private theorem ball_in_openUnit (a : ℝ) (A : 1/8≤a) (B : a≤7/8) :
    ball (fun _ : Fin 2=>a) (1/16) ⊆ openUnit := by
  intro x X i
  have X₀ : ‖x-(fun _ : Fin 2=>a)‖<1/16 := mem_ball_iff_norm.1 X
  have XX : |x i-a|<1/16 := (norm_le_pi_norm (x-(fun _ : Fin 2=>a)) i).trans_lt X₀
  obtain ⟨J,K⟩ := abs_lt.1 XX
  exact ⟨by linarith only [J,A],by linarith only [K,B]⟩

private theorem unit_inclusion : openUnit ⊆ unitSquare := by
  intro x X i _
  exact ⟨(X i).1.le,(X i).2.le⟩

private theorem chartBall_inside : ball chartCenter (1/16) ⊆ openUnit :=
  ball_in_openUnit (1/4) (by norm_num) (by norm_num)

private theorem correctionBall_inside : ball correctionCenter (1/16) ⊆ openUnit :=
  ball_in_openUnit (3/4) (by norm_num) (by norm_num)

private theorem meanBump_zero_on_patch {x : Plane} (X : x∈closedBall chartCenter (1/32)) :
    meanBump x=0 := by
  have Low : (1/2:ℝ)≤dist chartCenter correctionCenter := by
    rw [dist_eq_norm]
    have T := norm_le_pi_norm (chartCenter-correctionCenter) (0:Fin 2)
    change |(1:ℝ)/4-3/4|≤_ at T
    norm_num at T
    exact T
  have J : dist x chartCenter≤1/32 := X
  exact meanBump.zero_of_le_dist (by
    change 1/16≤dist x correctionCenter
    have K := dist_triangle chartCenter x correctionCenter
    rw [dist_comm chartCenter x] at K
    linarith only [J,K,Low])

private theorem globally_smooth_cutoff (Q : Plane→ℝ)
    (HQ : ContDiffOn ℝ ∞ Q (ball chartCenter (1/8))) :
    ContDiff ℝ ∞ (fun x=>cutBump x*Q x) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases X : x∈ball chartCenter (1/8)
  · exact cutBump.contDiffAt.mul (HQ.contDiffAt (isOpen_ball.mem_nhds X))
  · have R : x ∉ closedBall chartCenter (1/16) := by
      intro J
      exact X (mem_ball.2 ((mem_closedBall.1 J).trans_lt (by norm_num)))
    have E : (fun y=>cutBump y*Q y) =ᶠ[𝓝 x] (fun _=>0) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds R] with y Y
      have J : 1/16≤dist y chartCenter := (not_le.1 (fun h=>Y (mem_closedBall.2 h))).le
      rw [cutBump.zero_of_le_dist J,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq E

private theorem compactsquare : IsCompact unitSquare :=
  isCompact_univ_pi fun _=>isCompact_Icc

private theorem measurable_square : MeasurableSet unitSquare :=
  MeasurableSet.pi countable_univ (fun _ _=>measurableSet_Icc)

private theorem positive_compensating_mass : 0<(∫ x in unitSquare,meanBump x) := by
  have I : IntegrableOn (fun x=>meanBump x) unitSquare :=
    meanBump.continuous.continuousOn.integrableOn_compact compactsquare
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall meanBump.nonneg') I).2 ?_
  rw [meanBump.support_eq]
  have E : ball correctionCenter (1/16) ∩ unitSquare = ball correctionCenter (1/16) :=
    inter_eq_left.2 (correctionBall_inside.trans unit_inclusion)
  change 0<volume (ball correctionCenter (1/16) ∩ unitSquare)
  rw [E]
  exact measure_ball_pos volume correctionCenter (by norm_num)

theorem actual_unitSquare_mean_zero_local_preparation
    (Q : Plane→ℝ) (HQ : ContDiffOn ℝ ∞ Q (ball chartCenter (1/8))) :
    ∃ G : Plane→ℝ, LatticePeriodic G ∧ ContDiff ℝ ∞ G ∧
      (∫ x in unitSquare,G x)=0 ∧ EqOn G Q (closedBall chartCenter (1/32)) := by
  let P := fun x=>cutBump x*Q x
  let m := ∫ x in unitSquare,P x
  let b := ∫ x in unitSquare,meanBump x
  let G := fun x=>P x-(m/b)*meanBump x
  have b0 : 0<b := positive_compensating_mass
  have HP : ContDiff ℝ ∞ P := globally_smooth_cutoff Q HQ
  have HB : ContDiff ℝ ∞ (fun x => meanBump x) := meanBump.contDiff
  have HG : ContDiff ℝ ∞ G := HP.sub (contDiff_const.mul HB)
  have Z : SeamZero G := by
    intro x X
    have A : cutBump x=0 := cutBump.zero_of_le_dist (by
      change 1/16≤dist x chartCenter
      exact not_lt.1 (fun L=>X (chartBall_inside L)))
    have B : meanBump x=0 := meanBump.zero_of_le_dist (by
      change 1/16≤dist x correctionCenter
      exact not_lt.1 (fun L=>X (correctionBall_inside L)))
    simp only [G,P,A,B,zero_mul,mul_zero,sub_zero]
  have IG : (∫ x in unitSquare,G x)=0 := by
    have I₁ : IntegrableOn P unitSquare := HP.continuous.continuousOn.integrableOn_compact compactsquare
    have I₂ : IntegrableOn (fun x=>meanBump x) unitSquare :=
      meanBump.continuous.continuousOn.integrableOn_compact compactsquare
    unfold G
    rw [integral_sub I₁ (I₂.const_mul _),integral_const_mul]
    change m-(m/b)*b=0
    rw [div_mul_cancel₀ _ b0.ne',sub_self]
  refine ⟨periodize G,periodize_periodic G,smooth_periodize G Z HG,
    (periodize_integral_unitSquare G Z).trans IG,?_⟩
  intro x X
  have B : x∈ball chartCenter (1/16) := mem_ball.2 ((mem_closedBall.1 X).trans_lt (by norm_num))
  rw [periodize_eq_on_unitSquare G Z (unit_inclusion (chartBall_inside B))]
  have O : cutBump x=1 := cutBump.one_of_mem_closedBall X
  simp only [G,P,O,meanBump_zero_on_patch X,one_mul,mul_zero,sub_zero]

#print axioms actual_unitSquare_mean_zero_local_preparation

end
end SAQG.Gravity.Section27Fourier
