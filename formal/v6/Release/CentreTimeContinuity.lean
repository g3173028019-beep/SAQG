import Release.CentreUnitaryStrongLinear
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Strong time continuity of the fixed-momentum unitary group.
The uniform weighted cutoff estimate is independent of time. -/
namespace SAQG.Release.CentreUnitaryCutoff
open Filter Set ContinuousMap
open scoped Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cutoffEvolution_time_continuous (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (p ε : ℝ) (hε : 0<ε) : Continuous (cutoffEvolution R p ε) := by
  let b (t : ℝ) : C(spectrum ℂ R,ℂ) :=
    ⟨fun z => film p ε t (z:ℂ), (film_continuous p ε t hε).comp continuous_subtype_val⟩
  have hb : Continuous b := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hs : Continuous (fun q : ℝ × spectrum ℂ R =>
        centreFrequency p ε (q.2:ℂ).re) := by
      have hf : Continuous (fun r : ℝ => centreFrequency p ε r) := by
        unfold centreFrequency
        have hm : Continuous (fun r : ℝ => max r ε) := continuous_id.max continuous_const
        exact Real.continuous_sqrt.comp
          ((continuous_const.add (hm.inv₀ (fun r => (hε.trans_le (le_max_right r ε)).ne'))).sub
            continuous_const)
      exact hf.comp (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd))
    change Continuous fun q : ℝ × spectrum ℂ R =>
      Complex.exp (-(q.1:ℂ)*(centreFrequency p ε (q.2:ℂ).re:ℂ)*Complex.I)
    exact Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp continuous_fst).neg.mul
        (Complex.continuous_ofReal.comp hs)).mul continuous_const)
  refine ((cfcHom_continuous hR.isStarNormal).comp hb).congr ?_
  intro t
  exact (cfc_apply (film p ε t) R hR.isStarNormal
    (film_continuous p ε t hε).continuousOn).symm

theorem cutoff_unitary_range_error (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (hs : spectrum ℝ R ⊆ Icc 0 1) (p : ℝ) (V : ℝ→H ≃ₗᵢ[ℂ]H)
    (hV : ∀ t x, Tendsto (fun n => cutoffEvolution R p (cutoffMesh n) t x) atTop (𝓝 (V t x)))
    (n : ℕ) (t : ℝ) (y : H) :
    dist (V t (R y)) (cutoffEvolution R p (cutoffMesh n) t (R y)) ≤
      (2*cutoffMesh n)*‖y‖ := by
  have hd := (hV t (R y)).dist
    (tendsto_const_nhds (x:=cutoffEvolution R p (cutoffMesh n) t (R y)))
  have hb := ((tendsto_const_nhds (x:=2)).mul (cutoffMesh_tendsto.max
    (tendsto_const_nhds (x:=cutoffMesh n)))).mul (tendsto_const_nhds (x:=‖y‖))
  rw [max_eq_right (cutoffMesh_pos n).le] at hb
  refine le_of_tendsto_of_tendsto' hd hb (fun m => ?_)
  rw [dist_eq_norm]
  let A := (cutoffEvolution R p (cutoffMesh m) t-cutoffEvolution R p (cutoffMesh n) t)*R
  change ‖A y‖ ≤ _
  have hW := cutoffEvolution_weighted R hR hs p (cutoffMesh m) (cutoffMesh n)
    t (cutoffMesh_pos m) (cutoffMesh_pos n)
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))

theorem cutoff_unitary_limit_strong_continuous (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (hs : spectrum ℝ R ⊆ Icc 0 1) (hD : DenseRange R) (p : ℝ) (V : ℝ→H ≃ₗᵢ[ℂ]H)
    (hV : ∀ t x, Tendsto (fun n => cutoffEvolution R p (cutoffMesh n) t x) atTop (𝓝 (V t x))) :
    ∀ x, Continuous (fun t => V t x) := by
  intro x
  let U (n : ℕ) (t : ℝ) := cutoffEvolution R p (cutoffMesh n) t
  have hcont (n : ℕ) : Continuous (fun t => U n t x) :=
    (cutoffEvolution_time_continuous R hR p _ (cutoffMesh_pos n)).clm_apply continuous_const
  suffices hUni : TendstoUniformly (fun n t => U n t x) (fun t => V t x) atTop by
    exact hUni.continuous (Eventually.of_forall hcont).frequently
  refine Metric.tendstoUniformly_iff.2 ?_
  intro ε hε
  obtain ⟨w,hw,⟨y,rfl⟩⟩ := Metric.dense_iff.1 hD x (ε/3) (by positivity)
  have hdxy : dist (R y) x<ε/3 := hw
  have hT := (((tendsto_const_nhds (x:=2)).mul cutoffMesh_tendsto).mul
    (tendsto_const_nhds (x:=‖y‖)))
  simp only [mul_zero,zero_mul] at hT
  filter_upwards [hT.eventually (Iio_mem_nhds (show 0<ε/3 by positivity))] with n hn t
  have hD₁ : dist (V t x) (V t (R y)) = dist x (R y) := (V t).isometry.dist_eq _ _
  have hD₂ : dist (U n t (R y)) (U n t x)=dist (R y) x := by
    rw [dist_eq_norm,dist_eq_norm,←(U n t).map_sub]
    exact cutoffEvolution_isometric R hR p _ t (cutoffMesh_pos n) _
  have hD₃ := cutoff_unitary_range_error R hR hs p V hV n t y
  calc
    dist (V t x) (U n t x) ≤
        dist (V t x) (V t (R y))+
          (dist (V t (R y)) (U n t (R y))+dist (U n t (R y)) (U n t x)) :=
      (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
    _ < ε := by rw [hD₁,hD₂,dist_comm x]; linarith

#print axioms cutoffEvolution_time_continuous
#print axioms cutoff_unitary_limit_strong_continuous
end
end SAQG.Release.CentreUnitaryCutoff
