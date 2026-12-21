import Gravity.Section08ActualFrozenAffine
import Gravity.ReggeLiteralMeshTaylorSum
import Gravity.NormalMetricVolumeBounds

/-! Uniform physical nearby-frozen admissibility supplies both literal
cancellations in the original quartic Taylor remainder, without assuming
either of them. The true unintegrated edge/area estimates are still
independent analytic comparisons. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem flatFrozenCovectorMatrix_det_ne_zero :
    (frozenCovectorMatrix flatPairContinuous).det≠0 := by
  let M := frozenCovectorMatrix flatPairContinuous
  have K (q : Coord) (hq : M.mulVec q=0) : q=0 := by
    have H (j : Fin 4) : flatPair q (axis j)=0 := by
      have A := congrFun ((frozenCovectorMatrix_mulVec flatPairContinuous q).symm.trans hq) j
      exact A
    funext i
    have T := inverseBackground_raises q i
    change q i=0
    simpa only [H,mul_zero,Finset.sum_const_zero] using T.symm
  have J : Function.Injective M.mulVec := by
    intro x y h
    apply sub_eq_zero.mp
    apply K
    rw [Matrix.mulVec_sub,h,sub_self]
  exact ((M.isUnit_iff_isUnit_det).mp (Matrix.mulVec_injective_iff_isUnit.mp J)).ne_zero

set_option backward.isDefEq.respectTransparency false in
theorem physical_frozen_metric_nondeg_near_flat :
    ∃ ε>0, ∀ g : EdgeMetric Coord, ‖g-flatPairContinuous‖≤ε → (frozenCovectorMatrix g).det≠0 := by
  let G₀ := frozenCovectorMatrix flatPairContinuous
  let Q := ‖flatPairContinuous‖+1
  let C := 96*Q^3
  let ε := min 1 (|G₀.det|/(2*(C+1)))
  have hQ : 0≤Q := by unfold Q; positivity
  have hC : 0≤C := by unfold C; positivity
  have hdet : 0 < |G₀.det| := abs_pos.mpr flatFrozenCovectorMatrix_det_ne_zero
  have hε : 0<ε := lt_min zero_lt_one (div_pos hdet (by positivity))
  refine ⟨ε,hε,fun g hg=>?_⟩
  have hsmall : ‖g-flatPairContinuous‖≤1 := hg.trans (min_le_left _ _)
  have hAxis (i : Fin 4) : ‖axis i‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : 0≤(1:ℝ))).2
    intro j
    by_cases E : i=j <;> simp [axis,E]
  have HH (w : EdgeMetric Coord) (i j : Fin 4) : |w (axis j) (axis i)|≤‖w‖ := by
    rw [←Real.norm_eq_abs]
    exact (((w (axis j)).le_opNorm (axis i)).trans
      (mul_le_mul_of_nonneg_right (w.le_opNorm (axis j)) (norm_nonneg _))).trans
      (by nlinarith [mul_le_mul_of_nonneg_left (hAxis j) (norm_nonneg w),
        mul_le_mul_of_nonneg_right (hAxis i) (by positivity : 0≤‖w‖*‖axis j‖)])
  have gQ : ‖g‖≤Q := by
    have N := norm_add_le (g-flatPairContinuous) flatPairContinuous
    have R : g-flatPairContinuous+flatPairContinuous=g := by abel
    rw [R] at N
    unfold Q
    linarith
  have Hd (i j : Fin 4) : |frozenCovectorMatrix g i j-G₀ i j|≤‖g-flatPairContinuous‖ :=
    HH (g-flatPairContinuous) i j
  have W0 : 0≤‖g-flatPairContinuous‖ := by positivity
  have U := determinant_difference_bound (frozenCovectorMatrix g) G₀ Q ‖g-flatPairContinuous‖
    hQ W0 (fun i j=>(HH g i j).trans gQ)
    (fun i j=>(HH flatPairContinuous i j).trans (by unfold Q; linarith)) Hd
  have H := (mul_le_mul_of_nonneg_left hg hC)
  have t : C*ε < |G₀.det| := by
    have L : ε*(2*(C+1)) ≤ |G₀.det| :=
      (le_div_iff₀ (by positivity : 0<2*(C+1))).1 (min_le_right _ _)
    nlinarith [mul_nonneg hC hε.le]
  change |(frozenCovectorMatrix g).det-G₀.det|≤C*‖g-flatPairContinuous‖ at U
  intro Z
  rw [Z,zero_sub,abs_neg] at U
  exact (not_lt_of_ge (U.trans H)) t

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

structure PhysicalCircuitSizeInputs (G : PhysicalGeodesicHistory R)
    (z : ∀ n,H n→Ref 2) (n : ℕ) (t r δ Step RefB Rem Geo AreaB AreaDelta LinB : ℝ) : Prop where
  fit : ∀ h, RefB*r^2+Step*(R.registry n).localHingeScale h*r≤δ
  frozen_near : ∀ h, ‖G.taylorFrozenLengths n h t (R.hingeSample z n h)-R.taylorFlatLengths n h‖≤RefB*r^2
  length_inc : ∀ h, ‖G.taylorActualLengths n h t-G.taylorFrozenLengths n h t (R.hingeSample z n h)‖≤
    Step*(R.registry n).localHingeScale h*r
  metric_tail : ∀ h, ‖G.taylorMetricTail n h t (R.hingeSample z n h)‖≤Rem*((R.registry n).localHingeScale h)^2
  path_error : ∀ h, ‖G.taylorPathError n h t (R.hingeSample z n h)‖≤Geo*((R.registry n).localHingeScale h)^2*r^2
  area_bound : ∀ h, |G.hingeArea n h t|≤AreaB*((R.registry n).localHingeScale h)^2
  area_delta : ∀ h, |G.hingeArea n h t-R.taylorFlatArea n h|≤AreaDelta*((R.registry n).localHingeScale h)^2*r^2
  linear_bound : ∀ h, |(R.registry n).defect (G.taylorPerturbation t (R.hingeSample z n h)) h|≤
    LinB*((R.registry n).localHingeScale h)^2

theorem physical_geodesic_weighted_taylor_sum_from_actual_cancellations
    [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (H n)]
    (Ashape : UniformCausalShape R) (G : PhysicalGeodesicHistory R)
    (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ) (t Cshape F Step RefB Rem Geo AreaB AreaDelta LinB : ℝ)
    (hCshape : 0<Cshape) (hF : 0≤F) (hStep : 0≤Step) (hRef : 0≤RefB)
    (hRem : 0≤Rem) (hGeo : 0≤Geo) (hArea : 0≤AreaB) (hDel : 0≤AreaDelta) (hLin : 0≤LinB)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤Cshape)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (hg : Differentiable ℝ (fun x=>G.g (t,x))) :
    ∃ ε>0,∃ δ>0,∃ K≥0,∀ r≥0,∀ n,
      (∀ h,‖G.g (t,R.hingeSample z n h)-flatPairContinuous‖≤ε) →
      PhysicalCircuitSizeInputs G z n t r δ Step RefB Rem Geo AreaB AreaDelta LinB →
      |G.sampledAction φ z n t-
        ∑ h : H n,2*φ (R.hingeSample z n h)*R.taylorFlatArea n h*
          (R.registry n).defect (G.taylorPerturbation t (R.hingeSample z n h)) h|≤
      (K*r^2)*(physicalAdaptiveCountConstant Cshape*(volume : Measure Coord).real (R.domain n)) := by
  obtain ⟨ε,hε,B⟩ := Ashape.uniform_actual_frozen_admissibility G Cshape hCshape shape
  obtain ⟨e,he,C⟩ := physical_frozen_metric_nondeg_near_flat
  obtain ⟨δ,hδ,K,hK,W⟩ := physical_geodesic_weighted_taylor_sum_from_literal_mesh Ashape G z φ
    t Cshape F Step RefB Rem Geo AreaB AreaDelta LinB hCshape hF hStep hRef hRem hGeo hArea hDel hLin
    shape testBound
  refine ⟨min ε e,lt_min hε he,δ,hδ,K,hK,fun r hr n near V=>W r hr n ?_⟩
  have b (h : H n) := B n h t (R.hingeSample z n h) ((near h).trans (min_le_left ε e))
  refine ⟨fun h=>G.taylorFrozen_defect_zero n h t _ (b h),V.fit,V.frozen_near,V.length_inc,
    V.metric_tail,V.path_error,fun h=>G.taylorCircuit_affine_zero_at_flat n h t _ (hg _),
    fun h=>G.taylorCircuit_affine_zero_at_actual_frozen n h t _ (hg _)
      (C _ ((near h).trans (min_le_right ε e))) (b h),?_,V.area_bound,V.area_delta,V.linear_bound⟩
  intro h
  let P := physicalAnchor (R.registry n).A ((R.registry n).ref h)
  let x := P.triangle.tangent (refAxis 0)
  let y := P.triangle.tangent (refAxis 1)
  have A : P.triangle.gram.det=flatPair x x*flatPair y y-(flatPair x y)^2 := by
    rw [Matrix.det_fin_two]
    simp only [ProperParam.gram_apply,←flatPair_apply,x,y]
    rw [flatPair_comm (P.triangle.tangent (refAxis 1)) (P.triangle.tangent (refAxis 0)),pow_two]
  change flatPair x x*flatPair y y-(flatPair x y)^2≠0
  rw [←A]
  exact ((R.registry n).anchorTriangle_gram_pos h).ne'

#print axioms flatFrozenCovectorMatrix_det_ne_zero
#print axioms physical_frozen_metric_nondeg_near_flat
#print axioms physical_geodesic_weighted_taylor_sum_from_actual_cancellations
end
end SAQG.Sections.Gravity.ReggeInterpolation
