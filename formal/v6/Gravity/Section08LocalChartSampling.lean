import Gravity.Section08LocalChartHinge
import Gravity.Section08ActualChartWeakReference

/-! Each fixed chart sums only its truly registered local hinges.
The affine-vs-true coordinate sample displacement is estimated on
the same geometric triangle. Quartic packing occurs on the actual
local chart, so a full global incidence registry is not required. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 1650000

variable {Q T E H Q' T' E' H' : ℕ→Type}
variable {R : PhysicalFiniteRefinement Q T E H} {R' : PhysicalFiniteRefinement Q' T' E' H'}
variable [∀ n,Fintype (Q' n)] [∀ n,DecidableEq (Q' n)] [∀ n,Fintype (H' n)]

omit [∀ n,Fintype (Q' n)] [∀ n,DecidableEq (Q' n)] [∀ n,Fintype (H' n)] in
theorem actual_local_hinge_test_displacement
    (n : ℕ) (h : H n) (h' : H' n) (Ψ : Coord→Coord)
    (C : LocalPhysicalChartedHingeRegistry R R' n h h' Ψ) (z : Ref 2) (hz : z∈solid 2)
    (w : Coord→ℝ) (A L : ℝ) (hA : 0≤A) (hL : 0≤L)
    (chartLip : ∀ i,let P := (actualHingePlane R n h).triangle
      ‖Ψ (P.vertex i)-Ψ (P.embed z)‖≤A*‖P.vertex i-P.embed z‖)
    (testLip : ∀ x y,|w x-w y|≤L*‖x-y‖) :
    |w ((actualHingePlane R' n h').triangle.embed z)-w (Ψ ((actualHingePlane R n h).triangle.embed z))|≤
      (2*L*A)*(R.registry n).localHingeScale h := by
  let P := (actualHingePlane R n h).triangle
  let P' := (actualHingePlane R' n h').triangle
  have e : P'.embed z=P.affineVertexImage Ψ z := P.chart_sample_is_affine_image P' Ψ C.local_anchor_vertex_maps z
  change |w (P'.embed z)-w (Ψ (P.embed z))|≤_
  rw [e]
  have B := P.sampled_test_chart_interpolation_error Ψ w z hz A L hA hL chartLip testLip
  exact B.trans ((mul_le_mul_of_nonneg_left ((R.registry n).triangle_tangent_le_localHingeScale h)
    (mul_nonneg hL hA)).trans_eq (by ring))

theorem actual_local_chart_linear_reference_from_affine_samples
    (Ψ : Coord→Coord) (z : ∀ n,H n→Ref 2) (ι : ∀ n,H' n→H n)
    (w : Coord→ℝ) (p : Coord→EdgeMetric Coord)
    (C M N κ : ℝ) (hC : 0≤C) (hM : 0≤M) (hN : 0≤N) (hκ : 0≤κ)
    (shape : UniformCausalShape R') (patch : Set Coord) (T : PhysicalRefinementTest R' patch w C)
    (geom : PhysicalAdaptiveTaylorScope R' p (fun n h=>z n (ι n h)) M N κ)
    (hp : ContDiff ℝ 2 p) (hSym : ∀ x u v,p x u v=p x v u)
    (hz : ∀ n h,z n (ι n h)∈solid 2)
    (U' : Set Coord) (compact : IsCompact U') (scope : ∀ n,R'.domain n⊆U')
    (A : ℝ) (hA : 0≤A) (a : ℕ→ℝ) (nonneg : ∀ n,0≤a n) (vanish : Tendsto a atTop (𝓝 0))
    (sample : ∀ n h,|w (R'.hingeSample (fun n h=>z n (ι n h)) n h)-w (Ψ (R.hingeSample z n (ι n h)))|≤A*a n)
    (bulk : ℝ) (weak : Tendsto (R'.sampledLinearHingeSum p w (fun n h=>z n (ι n h))) atTop (𝓝 bulk)) :
    Tendsto (fun n=>∑ h : H' n,w (Ψ (R.hingeSample z n (ι n h)))*
      (2*R'.taylorFlatArea n h*(R'.registry n).defect p h)) atTop (𝓝 bulk) := by
  let zs := fun n h=>z n (ι n h)
  let K := (shape.maxStar:ℝ)*(48*κ*C^2*M*N)
  have K0 : 0≤K := by unfold K; positivity
  have DS (n : ℕ) (h : H' n) : |(R'.registry n).defect p h|≤K*((R'.registry n).localHingeScale h)^2 := by
    let D := R'.registry n
    have HL := (R'.face n).actualAdaptiveHingeGeometry D h (zs n h) (hz n h)
      (geom.localPatch n h) C M N hC hM hN (T.inverse_shape_bound n) (geom.ball_in_patch n h)
      (geom.normal_bound n h) (geom.conormal_bound n h)
    have hd := hp.differentiable (by norm_num)
    have B := physical_linear_defect_scale_two D h p (R'.hingeSample zs n h) (geom.localPatch n h)
      (D.localHingeScale h) C M N κ HL hκ (geom.convex n h) hp.continuous (geom.residual_continuity n h)
      (hd _) (fun x _=>hd x) (geom.component_drift n h) hSym
    exact B.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (shape.star_bound n h)) (by positivity)) (sq_nonneg _))
  let Y := ‖flatPairContinuous‖*4*(volume : Measure (Ref 2)).real (solid 2)
  have Y0 : 0≤Y := by unfold Y; positivity
  have FA (n : ℕ) (h : H' n) : |R'.taylorFlatArea n h|≤Y*((R'.registry n).localHingeScale h)^2 := by
    let D := R'.registry n
    let P := (actualHingePlane R' n h).triangle
    let v := D.localHingeScale h
    have G := P.area_tangent_bound
    have L := D.triangle_tangent_le_localHingeScale h
    change ‖P.tangent‖≤2*v at L
    change |P.properArea|≤Y*v^2
    rw [abs_of_nonneg P.properArea_nonnegative]
    apply G.trans
    unfold Y
    have NN := pow_le_pow_left₀ (norm_nonneg P.tangent) L 2
    calc
      _ ≤ (‖flatPairContinuous‖*(2*v)^2)*(volume : Measure (Ref 2)).real (solid 2) := by gcongr
      _ = _ := by ring
  let amp := fun n h=>2*R'.taylorFlatArea n h*(R'.registry n).defect p h
  let E := 2*Y*K
  have E0 : 0≤E := by unfold E; positivity
  have HA (n : ℕ) (h : H' n) : |amp n h|≤E*((R'.registry n).localHingeScale h)^4 := by
    unfold amp E
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (FA n h) (DS n h) (abs_nonneg _) (by positivity))
      (by norm_num)).trans_eq (by ring)
  let original := fun n=>∑ h : H' n,w (Ψ (R.hingeSample z n (ι n h)))*amp n h
  let charted := R'.sampledLinearHingeSum p w zs
  let Vol := physicalAdaptiveCountConstant C*(volume : Measure Coord).real U'
  have Err (n : ℕ) : |original n-charted n|≤(A*E*Vol)*a n := by
    have Eq : charted n=∑ h : H' n,w (R'.hingeSample zs n h)*amp n h := by
      unfold charted PhysicalFiniteRefinement.sampledLinearHingeSum
      apply Finset.sum_congr rfl
      intro h _
      change 2*(R'.registry n).defect p h*w (R'.hingeSample zs n h)*R'.taylorFlatArea n h=_
      unfold amp
      ring
    unfold original
    rw [Eq,←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have P := (physical_registered_adaptive_four_five (R'.registry n) (R'.face n)
      (R'.interiors_disjoint n) (T.maxScale n) C (T.scale_nonnegative n) hC
      (T.cell_scale_bound n) (T.inverse_shape_bound n)).1
    calc
      _ ≤ ∑ h : H' n,(A*a n*E)*((R'.registry n).localHingeScale h)^4 := by
        apply Finset.sum_le_sum
        intro h _
        rw [←sub_mul,abs_mul,abs_sub_comm (w (Ψ _))]
        exact (mul_le_mul (sample n h) (HA n h) (abs_nonneg _) (by positivity [nonneg n])).trans_eq (by ring)
      _ = (A*a n*E)*(∑ h : H' n,((R'.registry n).localHingeScale h)^4) := by rw [Finset.mul_sum]
      _ ≤ (A*a n*E)*(physicalAdaptiveCountConstant C*(volume : Measure Coord).real (R'.domain n)) :=
        mul_le_mul_of_nonneg_left P (by positivity [nonneg n])
      _ ≤ (A*a n*E)*Vol := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (measureReal_mono (scope n) compact.measure_lt_top.ne)
          (physicalAdaptiveCountConstant_nonneg C)) (by positivity [nonneg n])
      _ = _ := by ring
  have Squeeze : Tendsto (fun n=>original n-charted n) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    have H : Tendsto (fun _ : ℕ=>A*E*Vol) atTop (𝓝 (A*E*Vol)) := tendsto_const_nhds
    exact squeeze_zero (fun _=>abs_nonneg _) Err (by simpa only [mul_zero] using H.mul vanish)
  change Tendsto original atTop (𝓝 bulk)
  convert Squeeze.add weak using 1
  · funext n
    change original n=original n-charted n+charted n
    ring
  · simp

#print axioms actual_local_hinge_test_displacement
#print axioms actual_local_chart_linear_reference_from_affine_samples
end
end SAQG.Sections.Gravity.ReggeInterpolation
