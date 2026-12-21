import Gravity.Section27TorusTimeOpen

/-! Smooth physical-time averaging for arbitrary jointly smooth
periodic data. The proof differentiates its actual zero Fourier mode
and patches fixed local time cutoffs; no artificial zero-mean
hypothesis is imposed on the original data. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1150000

private theorem timedZeroSmooth (Q : SpaceTime→ℂ) (H : ContDiff ℝ ∞ Q)
    (P : SpatiallyPeriodic Q) : ContDiff ℝ ∞ (timedCoeff Q 0) := by
  have D (k : ℕ) : Differentiable ℝ (iteratedDeriv k (timedCoeff Q 0)) := by
    rw [timedCoeff_timePower Q H P]
    obtain ⟨C,J⟩ := timePower_smooth_periodic Q H P k
    intro t
    exact (hasTimeDerivAt_timedCoeff (timePower k Q) C J 0 t).differentiableAt
  exact contDiff_iff_iteratedDeriv.2 ⟨fun k _=>(D k).continuous,fun k _=>D k⟩

theorem actual_unit_square_time_average_smooth (Q : SpaceTime→ℝ) (H : ContDiff ℝ ∞ Q)
    (P : SpatiallyPeriodic Q) :
    ContDiff ℝ ∞ (fun t=>∫ x in unitSquare,Q (t,x)) := by
  let G : SpaceTime→ℂ := Complex.ofRealCLM ∘ Q
  have C : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp H
  have J : SpatiallyPeriodic G := fun t k x=>congrArg Complex.ofReal (P t k x)
  have R (t : ℝ) : (timedCoeff G 0 t).re=∫ x in unitSquare,Q (t,x) := by
    change (UnitAddTorus.mFourierCoeff (descend (complexify (fun x=>Q (t,x)))) 0).re=_
    rw [coeff_zero_complexify,Complex.ofReal_re,meanReal_eq_unitSquare _ (P t)]
  have D := Complex.reCLM.contDiff.comp (timedZeroSmooth G C J)
  change ContDiff ℝ ∞ (fun t=>(timedCoeff G 0 t).re) at D
  rwa [funext R] at D

theorem actual_unit_square_time_average_smoothOn (Q : SpaceTime→ℝ) (I : Set ℝ)
    (IO : IsOpen I) (H : ContDiffOn ℝ ∞ Q (I ×ˢ (univ : Set Plane)))
    (P : ∀ t∈I,LatticePeriodic (fun x=>Q (t,x))) :
    ContDiffOn ℝ ∞ (fun t=>∫ x in unitSquare,Q (t,x)) I := by
  intro t₀ T₀
  obtain ⟨r,hr,hI⟩ := Metric.isOpen_iff.1 IO t₀ T₀
  let b : ContDiffBump t₀ := ⟨r/4,r/2,by positivity,by linarith⟩
  let G := fun p : SpaceTime=>b p.1 * Q p
  have Out (t : ℝ) (T : t∉I) : b t=0 := by
    apply b.zero_of_le_dist
    change r/2≤dist t t₀
    apply not_lt.1
    intro E
    exact T (hI (mem_ball.2 (E.trans (by linarith))))
  have C : ContDiff ℝ ∞ G := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases T : p.1∈I
    · have J : p∈I ×ˢ (univ : Set Plane) := ⟨T,mem_univ _⟩
      exact ((b.contDiff.comp contDiff_fst).contDiffAt).mul
        (H.contDiffAt ((IO.prod isOpen_univ).mem_nhds J))
    · have C₀ : p.1∉closedBall t₀ (r/2) := by
        intro J
        exact T (hI (mem_ball.2 ((mem_closedBall.1 J).trans_lt (by linarith))))
      have E : G =ᶠ[𝓝 p] (fun _ : SpaceTime=>0) := by
        have V : IsOpen (Prod.fst ⁻¹' ((closedBall t₀ (r/2))ᶜ : Set ℝ) : Set SpaceTime) :=
          isClosed_closedBall.isOpen_compl.preimage continuous_fst
        filter_upwards [V.mem_nhds C₀] with q Qq
        have L : r/2≤dist q.1 t₀ := (not_le.1 fun Y=>Qq (mem_closedBall.2 Y)).le
        unfold G
        rw [b.zero_of_le_dist L,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq E
  have L : SpatiallyPeriodic G := by
    intro t k x
    by_cases T : t∈I
    · exact congrArg (fun y : ℝ=>b t*y) (P t T k x)
    · simp [G,Out t T]
  have E : (fun t=>∫ x in unitSquare,Q (t,x)) =ᶠ[𝓝 t₀]
      (fun t=>∫ x in unitSquare,G (t,x)) := by
    filter_upwards [ball_mem_nhds t₀ (by positivity : 0<r/4)] with t T
    have X : b t=1 := b.one_of_mem_closedBall (mem_closedBall.2 (mem_ball.1 T).le)
    apply integral_congr_ae
    exact Eventually.of_forall (fun x=>by change Q (t,x)=b t*Q (t,x); rw [X,one_mul])
  exact ((actual_unit_square_time_average_smooth G C L).contDiffAt.congr_of_eventuallyEq E).contDiffWithinAt

#print axioms actual_unit_square_time_average_smooth
#print axioms actual_unit_square_time_average_smoothOn
end
end SAQG.Full.Gravity.ProductScreen

