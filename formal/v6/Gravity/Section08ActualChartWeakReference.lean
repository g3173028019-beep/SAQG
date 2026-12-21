import Gravity.Section08ActualChartLocalRemainder
import Gravity.Section08FixedChartWeakComparison

/-! At a fixed actual chart the *linear reference* can be evaluated
at the true images of the original samples, not just at the affine
recharted sample. Thus the weak comparison serves the common physical
partition without a mismatched weight evaluation. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes GeodesicRescaled
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 2100000

variable {Q T E H : ℕ→Type} {R R' : PhysicalFiniteRefinement Q T E H}
variable [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (H n)]
variable [∀ n,Fintype (T n)] [∀ n,Fintype (E n)] [∀ n,DecidableEq (H n)]

theorem actual_chart_linear_reference_at_original_sample
    (G : PhysicalGeodesicHistory R) (G' : PhysicalGeodesicHistory R') (t : ℝ)
    (Ψ : Coord→Coord) (Ω patch : Set Coord) (φ : Coord→ℝ) (z : ∀ n,H n→Ref 2)
    (chart : PhysicalRechartedSampleSequence G G' Ψ Ω t z φ)
    (U U' : Set Coord) (hU : IsCompact U) (hU' : IsCompact U')
    (scope : ∀ n,R.domain n⊆U) (scope' : ∀ n,R'.domain n⊆U')
    (Ash : UniformCausalShape R') (L C M N κ P : ℝ) (hL : 0≤L) (hC : 0≤C)
    (hM : 0≤M) (hN : 0≤N) (hκ : 0≤κ) (_hP : 0≤P)
    (A : PhysicalRefinementTest R' patch φ C)
    (p : Coord→EdgeMetric Coord) (hp : ContDiff ℝ 2 p) (hSym : ∀ x u v,p x u v=p x v u)
    (hLip : metricLipschitzOn p patch L) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (geom : PhysicalAdaptiveTaylorScope R' p z M N κ)
    (scale : ∀ n h,(chart.reg n h).B≤P) :
    Tendsto (fun n=>∑ h : H n,φ (Ψ (R.hingeSample z n h))*
      (2*R'.taylorFlatArea n h*(R'.registry n).defect p h)) atTop
      (𝓝 (invariantVolumeFactor*(∫ x,classicalFlatScalar inverseBackground
        (fun y i j=>p y (axis i) (axis j)) x*φ x))) := by
  let K := (Ash.maxStar:ℝ)*(48*κ*C^2*M*N)
  have K0 : 0≤K := by unfold K; positivity
  have DS (n : ℕ) (h : H n) : |(R'.registry n).defect p h|≤K*((R'.registry n).localHingeScale h)^2 := by
    let D := R'.registry n
    have HL := (R'.face n).actualAdaptiveHingeGeometry D h (z n h) (chart.sample n h)
      (geom.localPatch n h) C M N hC hM hN (A.inverse_shape_bound n) (geom.ball_in_patch n h)
      (geom.normal_bound n h) (geom.conormal_bound n h)
    have hd := hp.differentiable (by norm_num)
    have B := physical_linear_defect_scale_two D h p (R'.hingeSample z n h) (geom.localPatch n h)
      (D.localHingeScale h) C M N κ HL hκ (geom.convex n h) hp.continuous (geom.residual_continuity n h)
      (hd _) (fun x _=>hd x) (geom.component_drift n h) hSym
    exact B.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Ash.star_bound n h)) (by positivity)) (sq_nonneg _))
  let Y := ‖flatPairContinuous‖*4*(volume : Measure (Ref 2)).real (solid 2)
  have Y0 : 0≤Y := by unfold Y; positivity
  have FA (n : ℕ) (h : H n) : |R'.taylorFlatArea n h|≤Y*((R'.registry n).localHingeScale h)^2 := by
    let D := R'.registry n
    let H := (actualHingePlane R' n h).triangle
    let a := D.localHingeScale h
    have C₀ : 0≤a := (D.localHingeScale_pos h).le
    have G := H.area_tangent_bound
    have A := D.triangle_tangent_le_localHingeScale h
    change ‖H.tangent‖≤2*a at A
    change |H.properArea|≤Y*a^2
    rw [abs_of_nonneg H.properArea_nonnegative]
    apply G.trans
    unfold Y
    have NN := pow_le_pow_left₀ (norm_nonneg H.tangent) A 2
    calc
      _ ≤ (‖flatPairContinuous‖*(2*a)^2)*(volume : Measure (Ref 2)).real (solid 2) := by gcongr
      _ = _ := by ring
  let amp := fun n h=>2*R'.taylorFlatArea n h*(R'.registry n).defect p h
  let E := 2*Y*K*P^4
  have E0 : 0≤E := by unfold E; positivity
  have HA (n : ℕ) (h : H n) : |amp n h|≤E*((R.registry n).localHingeScale h)^4 := by
    let a := (R.registry n).localHingeScale h
    have hB := (chart.reg n h).posB.le
    have C₁ : (R'.registry n).localHingeScale h≤P*a := by
      rw [(chart.reg n h).actual_registered_local_scale]
      exact mul_le_mul_of_nonneg_right (scale n h) ((R.registry n).localHingeScale_pos h).le
    have D := mul_le_mul (FA n h) (DS n h) (abs_nonneg _) (by positivity)
    unfold amp
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),mul_assoc]
    calc
      _≤2*((Y*((R'.registry n).localHingeScale h)^2)*(K*((R'.registry n).localHingeScale h)^2)) :=
        mul_le_mul_of_nonneg_left D (by norm_num)
      _=(2*Y*K)*((R'.registry n).localHingeScale h)^4 := by ring
      _≤(2*Y*K)*(P*a)^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ((R'.registry n).localHingeScale_pos h).le C₁ _) (by positivity)
      _=E*((R.registry n).localHingeScale h)^4 := by unfold E a; ring
  let original := fun n=>∑ h : H n,φ (Ψ (R.hingeSample z n h))*amp n h
  let charted := R'.sampledLinearHingeSum p φ z
  let limit := invariantVolumeFactor*(∫ x,classicalFlatScalar inverseBackground
        (fun y i j=>p y (axis i) (axis j)) x*φ x)
  have HWeak : Tendsto charted atTop (𝓝 limit) :=
    physical_adaptive_sampled_from_affine_cancellation R' patch φ Ash L C hL hC A p hp hSym hLip
      hφ hc z M N κ chart.testLip hM hN hκ chart.test_nonneg geom chart.test_Lip chart.sample U' hU' scope'
  let Co := 2*chart.testLip*chart.chartLip*E
  let Vol := physicalAdaptiveCountConstant chart.sourceShape*(volume : Measure Coord).real U
  have Co0 : 0≤Co := by unfold Co; positivity [chart.test_nonneg,chart.chart_nonneg]
  have Err (n : ℕ) : |charted n-original n|≤Co*(chart.a n*Vol) := by
    have hErr := physical_adaptive_chart_sample_replacement (R.registry n) (R.face n) (R.interiors_disjoint n)
      (chart.a n) chart.sourceShape chart.chartLip chart.testLip E (chart.nonneg n)
      chart.shape_nonneg chart.chart_nonneg chart.test_nonneg E0 (chart.cellScale n) (chart.shape n)
      (z n) (chart.sample n) (fun h=>(actualHingePlane R' n h).triangle) Ψ
      (fun h=>(chart.reg n h).anchor_vertex_maps) (chart.chart_sample_Lip n) φ chart.test_Lip
      (amp n) (HA n)
    have Eq : charted n=
        ∑ h : H n,φ ((actualHingePlane R' n h).triangle.embed (z n h))*amp n h := by
      unfold charted PhysicalFiniteRefinement.sampledLinearHingeSum
      apply Finset.sum_congr rfl
      intro h _
      change 2*(R'.registry n).defect p h*φ ((actualHingePlane R' n h).triangle.embed (z n h))*
        R'.taylorFlatArea n h=_
      unfold amp
      ring
    rw [Eq]
    exact hErr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (measureReal_mono (scope n) hU.measure_lt_top.ne)
        (physicalAdaptiveCountConstant_nonneg _)) (chart.nonneg n)) Co0)
  have Squeeze : Tendsto (fun n=>original n-charted n) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    have H0 : Tendsto (fun _ : ℕ=>Co) atTop (𝓝 Co) := tendsto_const_nhds
    have HV : Tendsto (fun _ : ℕ=>Vol) atTop (𝓝 Vol) := tendsto_const_nhds
    apply squeeze_zero (fun _=>abs_nonneg _) (fun n=>abs_sub_comm (original n) (charted n) ▸ Err n)
    simpa only [zero_mul,mul_zero] using H0.mul (chart.vanishes.mul HV)
  change Tendsto original atTop (𝓝 limit)
  convert Squeeze.add HWeak using 1
  · funext n
    ring
  · simp

#print axioms actual_chart_linear_reference_at_original_sample
end
end SAQG.Sections.Gravity.ReggeInterpolation
