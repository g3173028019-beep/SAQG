import Dynamics.ShearCommutingDensityMeasure
import Mathlib.MeasureTheory.Measure.Support

/-! The exact first diagonal spectral edge of §15. It is the actual
least loaded zero-load pole, not the arbitrary conservative δ used
when the finite measure was constructed. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 630000

variable {ι : Type*} [Fintype ι]

private theorem raw_commuting_density_measurable (m : ι→ℝ) (M x a b : ℝ) :
    Measurable (actualCommutingDensity m M x a b) := by
  unfold actualCommutingDensity
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  apply Finset.measurable_sum
  intro i _
  have D : Measurable (fun p : ℝ×(ℝ×ℝ)=>commutingPairDensity M (commutingControlMass m x i p.2) p.1) := by
    unfold commutingPairDensity commutingControlMass oneBranchPairDensity pairDiscriminant
    apply Measurable.ite
    · exact measurableSet_lt (by fun_prop) measurable_fst
    · fun_prop
    · exact measurable_const
  exact D.lintegral_prod_right'

theorem actual_commuting_exact_edge_ae (m : ι→ℝ) (M x a b δ : ℝ) (i₀ : ι)
    (M0 : 0≤M) (X : 0≤x) (D : 0<δ) (G : ∀ i,δ≤m i) (I : ∀ i,m i₀≤m i) :
    ∀ᵐ s ∂(commutingPhysicalShear m M x a b δ M0 X D G).mu, 4*(m i₀+x)≤s := by
  classical
  change ∀ᵐ s ∂(∑ i,commutingSingleMeasure m M x a b i), 4*(m i₀+x)≤s
  rw [ae_finsetSum_measure_iff]
  intro i _
  have P : Measurable (commutingShelledPole m x i) := by
    unfold commutingShelledPole commutingControlMass parameterFraction; fun_prop
  rw [commutingSingleMeasure,ae_map_iff (p:=fun s=>4*(m i₀+x)≤s) P.aemeasurable measurableSet_Ici]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [commuting_samples_ae a b] with q Q
  have y0 : 0<m i₀+x := by linarith [G i₀]
  have u : 0<parameterFraction q.2 := mul_pos Q.2.2.1 (sub_pos.2 Q.2.2.2)
  have F : parameterFraction q.2≤1/4 := by unfold parameterFraction; nlinarith [sq_nonneg (q.2-1/2)]
  unfold commutingShelledPole commutingControlMass
  apply (le_div_iff₀ u).2
  calc
    4*(m i₀+x)*parameterFraction q.2≤4*(m i₀+x)*(1/4) := mul_le_mul_of_nonneg_left F (by positivity)
    _≤m i+x+q.1.1+q.1.2 := by linarith [I i,Q.1.1,Q.2.1.1]

/-- Exact closure of the physical diagonal spectral support, including
the edge even though the underlying absolutely continuous measure has
no point atom there. -/
theorem actual_commuting_exact_support (m : ι→ℝ) (M x a b δ : ℝ) (i₀ : ι)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ)
    (G : ∀ i,δ≤m i) (I : ∀ i,m i₀≤m i) :
    (commutingPhysicalShear m M x a b δ M0.le X D G).mu.support=Ici (4*(m i₀+x)) := by
  let P := commutingPhysicalShear m M x a b δ M0.le X D G
  let lo := 4*(m i₀+x)
  have U : P.mu.support⊆Ici lo := Measure.support_subset_of_isClosed isClosed_Ici
    (actual_commuting_exact_edge_ae m M x a b δ i₀ M0.le X D G I)
  have J : Ioi lo⊆P.mu.support := by
    intro s S
    refine (Measure.mem_support_iff_forall s).2 ?_
    intro W WW
    obtain ⟨r,R,RW⟩ := Metric.mem_nhds_iff.1 WW
    let d := min r ((s-lo)/2)
    have d0 : 0<d := lt_min R (half_pos (sub_pos.2 S))
    let C := Metric.ball s d
    have Csub : C⊆W := (Metric.ball_subset_ball (min_le_left _ _)).trans RW
    have O : ∀ t∈C,lo<t := by
      intro t T
      have E := abs_lt.1 (by simpa [C,Metric.mem_ball,Real.dist_eq] using T : |t-s|<d)
      have J : d≤(s-lo)/2 := min_le_right _ _
      have SS : lo<s := S
      linarith [E.1,SS]
    apply lt_of_lt_of_le _ (measure_mono Csub)
    have V : 0<(volume : Measure ℝ) C := by
      unfold C
      rw [Real.volume_ball]
      exact ENNReal.ofReal_pos.2 (by positivity)
    change 0<P.mu C
    rw [actual_commuting_same_measure_density m M x a b δ M0.le X D G,
      withDensity_apply _ Metric.isOpen_ball.measurableSet]
    have T : C⊆Function.support (actualCommutingDensity m M x a b) := by
      intro t T
      exact (actual_commuting_density_pos_after_true_edge m M x a b t i₀ M0 A B
        (lt_of_lt_of_le (D.trans_le (G i₀)) (by linarith : m i₀≤m i₀+x)) (O t T)).ne'
    apply (lintegral_pos_iff_support (raw_commuting_density_measurable m M x a b)).2
    have h : (volume.restrict C) C=(volume : Measure ℝ) C := by
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,inter_self]
    exact (h.symm ▸ V).trans_le (measure_mono T)
  apply subset_antisymm U
  rw [←closure_Ioi]
  exact closure_minimal J Measure.isClosed_support

#print axioms actual_commuting_exact_edge_ae
#print axioms actual_commuting_exact_support
end
end SAQG.Full.Dynamics
