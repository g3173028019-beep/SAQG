import Gravity.Section08RestrictedAtlasChart

/-! The local nonlinear comparison and fixed-radius flat weak limit
are rebuilt from the restricted chart's own registered cells. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes GeodesicRescaled
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 2200000

variable {Q T E H Q' T' E' H' : ℕ→Type}
variable {R : PhysicalFiniteRefinement Q T E H} {R' : PhysicalFiniteRefinement Q' T' E' H'}
variable {G : PhysicalGeodesicHistory R} {G' : PhysicalGeodesicHistory R'}
variable {t : ℝ} {z : ∀ n,H n→Ref 2} {r δ Cvol Jb Lbound : ℝ} {S : ℕ}
variable {Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB : ℝ}

def RestrictedNormalAtlasChart.extendedReference
    (P : RestrictedNormalAtlasChart G G' t z r δ Cvol Jb Lbound S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB)
    (n : ℕ) (h : H n) : ℝ :=
  extendLocalHinge (P.ι n) (chartLinearHingeReference G' t n) h

theorem RestrictedNormalAtlasChart.actual_local_reference_weak
    [∀ n,Fintype (H n)]
    [∀ n,Fintype (Q' n)] [∀ n,DecidableEq (Q' n)] [∀ n,Fintype (H' n)]
    [∀ n,Fintype (T' n)] [∀ n,Fintype (E' n)] [∀ n,DecidableEq (H' n)]
    (P : RestrictedNormalAtlasChart G G' t z r δ Cvol Jb Lbound S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB)
    (a : ℕ→ℝ) (nonneg : ∀ n,0≤a n) (vanish : Tendsto a atTop (𝓝 0))
    (scale : ∀ n h,(R.registry n).localHingeScale h≤a n) :
    Tendsto (fun n=>∑ h : H n,P.D.sourceTest (R.hingeSample z n h)*P.extendedReference n h)
      atTop (𝓝 P.D.linearBulk) := by
  let zs := fun n h=>z n (P.ι n h)
  let p := historyChartStrain G' t
  have sym : ∀ x u v,p x u v=p x v u := by
    intro x u v
    change G'.g (t,x) u v-flatPair u v=G'.g (t,x) v u-flatPair v u
    rw [G'.metric_symm,flatPair_comm u v]
  have weak := physical_adaptive_sampled_from_affine_cancellation R' P.patch P.D.w P.shape P.L P.C
    P.hL P.hC P.test p P.hSmooth sym P.lip P.wSmooth P.wSupport zs P.M P.N P.κ P.W
    P.hM P.hN P.hκ P.hW P.chartGeom P.wLip P.sample P.U' P.compactU' P.chartScope
  have E := actual_chart_linear_bulk_same_cochain G' t P.D.w
  rw [←P.exactMetric,←ActualDensityPartitionChart.linearBulk] at E
  rw [E] at weak
  have sample (n : ℕ) (h' : H' n) :
      |P.D.w (R'.hingeSample zs n h')-P.D.w (P.D.Ψ (R.hingeSample z n (P.ι n h')))|≤(2*P.W*P.A)*a n := by
    have J := actual_local_hinge_test_displacement n (P.ι n h') h' P.D.Ψ (P.reg n h')
      (zs n h') (P.sample n h') P.D.w P.A P.W P.hA P.hW (P.chartLip n h') P.wLip
    exact J.trans (mul_le_mul_of_nonneg_left (scale n (P.ι n h')) (by positivity [P.hW,P.hA]))
  have op := actual_local_chart_linear_reference_from_affine_samples P.D.Ψ z (fun n h=>P.ι n h)
    P.D.w p P.C P.M P.N P.κ P.hC P.hM P.hN P.hκ P.shape P.patch P.test P.chartGeom P.hSmooth
    sym P.sample P.U' P.compactU' P.chartScope (2*P.W*P.A) (by positivity [P.hW,P.hA])
    a nonneg vanish sample P.D.linearBulk weak
  have eq (n : ℕ) : (∑ h : H n,P.D.sourceTest (R.hingeSample z n h)*P.extendedReference n h)=
      ∑ h' : H' n,P.D.w (P.D.Ψ (R.hingeSample z n (P.ι n h')))*chartLinearHingeReference G' t n h' := by
    rw [show (∑ h : H n,P.D.sourceTest (R.hingeSample z n h)*P.extendedReference n h)=_
      from actual_local_hinge_sum_reindex (P.ι n) (fun h=>P.D.sourceTest (R.hingeSample z n h))
        (chartLinearHingeReference G' t n)]
    apply Finset.sum_congr rfl
    intro h _
    rw [P.weight n h]
  simp_rw [eq]
  exact op

theorem RestrictedNormalAtlasChart.actual_local_nonlinear_remainder
    (P : RestrictedNormalAtlasChart G G' t z r δ Cvol Jb Lbound S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB)
    (K : ℝ) (hK : 0≤K)
    (testK : ∀ n,PhysicalCircuitTaylorInputs G' (fun n h'=>z n (P.ι n h')) n t r δ Step RefB Rem Geo AreaB AreaDelta LinB→
      ∀ h', |actualHingeCurvatureDensity G' t n h'-2*R'.taylorFlatArea n h'*
        (R'.registry n).defect (G'.taylorPerturbation t (R'.hingeSample (fun n h'=>z n (P.ι n h')) n h')) h'|≤
        K*r^2*((R'.registry n).localHingeScale h')^4) :
    ∀ᶠ n in atTop,∀ h,P.D.sourceTest (R.hingeSample z n h)≠0→
      |actualHingeCurvatureDensity G t n h-P.extendedReference n h|≤
      K*r^2*(Lbound*(R.registry n).localHingeScale h)^4 := by
  filter_upwards [P.actual_local_taylor_inputs] with n hn h hs
  obtain ⟨h',rfl⟩ := P.cover n h hs
  rw [RestrictedNormalAtlasChart.extendedReference,extendLocalHinge_apply,←P.actual_local_source_hinge_density n h']
  have T := testK n hn h'
  have E : (R'.registry n).defect
      (G'.taylorPerturbation t (R'.hingeSample (fun n h'=>z n (P.ι n h')) n h')) h'=
      (R'.registry n).defect (historyChartStrain G' t) h' := by
    unfold PhysicalGeodesicHistory.taylorPerturbation historyChartStrain
    rw [(R'.registry n).defect_subtract_constant_metric _ P.actual_local_history_C1.continuous _ h',
      (R'.registry n).defect_subtract_constant_metric _ P.actual_local_history_C1.continuous _ h']
  rw [E,(P.reg n h').actual_local_registered_scale] at T
  exact T.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (P.reg n h').posB.le ((R.registry n).localHingeScale_pos (P.ι n h')).le)
    (mul_le_mul_of_nonneg_right (P.chartFactor n h') ((R.registry n).localHingeScale_pos (P.ι n h')).le) _)
    (mul_nonneg hK (sq_nonneg r)))

#print axioms RestrictedNormalAtlasChart.actual_local_reference_weak
#print axioms RestrictedNormalAtlasChart.actual_local_nonlinear_remainder
end
end SAQG.Sections.Gravity.ReggeInterpolation
