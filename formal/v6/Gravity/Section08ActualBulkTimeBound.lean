import Gravity.Section08ActualBulkDensityRegularity

/-! The third continuum time derivative in the actual §8 centered
argument is bounded on a compact time window by dominated smooth
integration of the literal coordinate scalar density. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 2050000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem original_actual_curvature_integral_contDiffOn
    (G : PhysicalGeodesicHistory R) (φ : Coord→ℝ) (hφ : ContDiff ℝ 3 φ) (compact : HasCompactSupport φ)
    (U : Set ℝ) (openU : IsOpen U)
    (reg : ContDiff ℝ 5 G.g)
    (det : ∀ t∈U,∀ x∈tsupport φ,Matrix.det (historyCoordinateComponents G t x : Matrix4)<0) :
    ContDiffOn ℝ 3 (actualTestedContinuumAction G φ) U := by
  let K := tsupport φ
  let M : HistorySpaceTime→MetricComponents := fun p=>historyCoordinateComponents G p.1 p.2
  let f : ℝ→Coord→ℝ := fun t x=>φ x*actualSmoothCoordinateCurvatureDensity (historyCoordinateComponents G t) x
  have comp (i j : Fin 4) : ContDiff ℝ 5 (fun p=>M p i j) :=
    (reg.clm_apply contDiff_const).clm_apply contDiff_const
  have D : ContDiffOn ℝ 3 (Function.uncurry f) (U×ˢK) := by
    intro y hy
    have h := original_actual_curvature_density_joint_C3At M y comp (det y.1 hy.1 y.2 hy.2)
    exact ((hφ.comp contDiff_snd).contDiffAt.mul h).contDiffWithinAt
  have C := D.parametric_integral (μ:=(volume : Measure Coord)) openU (show IsCompact K from compact)
    (show K⊆K from subset_rfl) (show (volume : Measure Coord) K≠⊤ from compact.measure_lt_top.ne)
  have w : (fun t=>∫ x in K,f t x)=actualTestedContinuumAction G φ := by
    funext t
    unfold actualTestedContinuumAction
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by
      change φ x*actualSmoothCoordinateCurvatureDensity (historyCoordinateComponents G t) x=0
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul])
  rwa [w] at C

theorem original_actual_continuum_action_compact_third_bound
    (G : PhysicalGeodesicHistory R) (φ : Coord→ℝ) (hφ : ContDiff ℝ 3 φ) (compact : HasCompactSupport φ)
    (τ R₀ : ℝ) (smaller : τ<R₀) (reg : ContDiff ℝ 5 G.g)
    (det : ∀ t∈Ioo (-R₀) R₀,∀ x∈tsupport φ,Matrix.det (historyCoordinateComponents G t x : Matrix4)<0) :
    ∃ B≥0,∀ t,|t|≤τ→ContDiffAt ℝ 3 (actualTestedContinuumAction G φ) t ∧
      |iteratedDeriv 3 (actualTestedContinuumAction G φ) t|≤B := by
  let f := actualTestedContinuumAction G φ
  let U := Ioo (-R₀) R₀
  have smooth : ContDiffOn ℝ 3 f U :=
    original_actual_curvature_integral_contDiffOn G φ hφ compact U isOpen_Ioo reg det
  have uD : UniqueDiffOn ℝ U := isOpen_Ioo.uniqueDiffOn
  have smoothat (t : ℝ) (ht : t∈U) : ContDiffAt ℝ 3 f t :=
    (smooth t ht).contDiffAt (isOpen_Ioo.mem_nhds ht)
  have H := smooth.continuousOn_iteratedDerivWithin (m:=3) (by norm_num) uD
  have C : ContinuousOn (iteratedDeriv 3 f) U :=
    H.congr (fun t ht=>(iteratedDerivWithin_eq_iteratedDeriv uD (smoothat t ht) ht).symm)
  have sub : Icc (-τ) τ⊆U := fun _ h=>⟨(neg_lt_neg smaller).trans_le h.1,h.2.trans_lt smaller⟩
  have B := (isCompact_Icc.bddAbove_image (C.abs.mono sub) :
    BddAbove ((fun t=>|iteratedDeriv 3 f t|) '' Icc (-τ) τ))
  obtain ⟨B,HB⟩ := B
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro t ht
  have tI : t∈Icc (-τ) τ := abs_le.mp ht
  exact ⟨smoothat t (sub tI),(HB (mem_image_of_mem _ tI)).trans (le_max_left _ _)⟩

#print axioms original_actual_curvature_integral_contDiffOn
#print axioms original_actual_continuum_action_compact_third_bound
end
end SAQG.Sections.Gravity.ReggeInterpolation
