import Gravity.ReggePhysicalAdaptiveAssembly
import Gravity.ReggeAdaptiveHingeGeometry
import Gravity.ReggeTaylorSampledLimit

/-! Physical point-sampled linearized weak limit on the very same
registered adaptive mesh, without a quasi-uniform cell count. Actual
quadrature error is quintic in the *local* hinge scale and sums by the
true physical owner-volume bound. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 1100000

def adaptiveQuadratureConst (L K : ℝ) : ℝ :=
  4*K*L*(‖flatPairContinuous‖*4*(volume : Measure (Ref 2)).real (solid 2))

theorem adaptiveQuadratureConst_nonneg (L K : ℝ) (hL : 0≤L) (hK : 0≤K) :
    0≤adaptiveQuadratureConst L K := by unfold adaptiveQuadratureConst; positivity

theorem actual_local_hinge_quadrature {T H : Type} (D : PhysicalDevelopedRegistry T H)
    (h : H) (p : Coord→EdgeMetric Coord) (φ : Coord→ℝ) (hφ : Continuous φ)
    (z : Ref 2) (hz : z∈solid 2) (L K : ℝ) (hL : 0≤L) (hK : 0≤K)
    (lip : ∀ x y,|φ x-φ y|≤L*‖x-y‖)
    (hdef : |D.defect p h|≤K*(D.localHingeScale h)^2) :
    let P := (physicalAnchor D.A (D.ref h)).triangle
    |2*D.defect p h*φ (P.embed z)*P.properArea-
      2*D.defect p h*(∫ x,φ x ∂P.measure)|≤adaptiveQuadratureConst L K*(D.localHingeScale h)^5 := by
  let a := D.localHingeScale h
  let P := (physicalAnchor D.A (D.ref h)).triangle
  let e := D.defect p h
  let V := (volume : Measure (Ref 2)).real (solid 2)
  let Rho := ‖flatPairContinuous‖*4*V
  have ha : 0≤a := (D.localHingeScale_pos h).le
  have hT : ‖P.tangent‖≤2*a := D.triangle_tangent_le_localHingeScale h
  have hArea : P.properArea≤Rho*a^2 := by
    calc
      _≤(‖flatPairContinuous‖*‖P.tangent‖^2)*V := P.area_tangent_bound
      _≤(‖flatPairContinuous‖*(2*a)^2)*V := by gcongr
      _=_ := by unfold Rho; ring
  have hI : |φ (P.embed z)*P.properArea-(∫ x,φ x ∂P.measure)|≤(2*L*a)*(Rho*a^2) := by
    rw [abs_sub_comm]
    have hh := P.sample_error φ hφ z hz L hL lip
    have hLT : L*‖P.tangent‖≤2*L*a :=
      (mul_le_mul_of_nonneg_left hT hL).trans_eq (by ring)
    exact hh.trans (mul_le_mul hLT hArea P.properArea_nonnegative (by positivity))
  change |2*e*φ (P.embed z)*P.properArea-2*e*(∫ x,φ x ∂P.measure)|≤_
  rw [show 2*e*φ (P.embed z)*P.properArea-2*e*(∫ x,φ x ∂P.measure)=
      2*(e*(φ (P.embed z)*P.properArea-(∫ x,φ x ∂P.measure))) by ring,abs_mul,abs_mul]
  rw [abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  calc
    _≤2*((K*a^2)*((2*L*a)*(Rho*a^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hdef hI (abs_nonneg _) (by positivity)) (by norm_num)
    _=_ := by unfold adaptiveQuadratureConst a Rho V; ring

variable {Q T E H : ℕ→Type}

theorem physical_adaptive_sampled_hinge_error
    [∀ n,Fintype (Q n)] [∀ n,Fintype (H n)] [∀ n,DecidableEq (Q n)]
    (R : PhysicalFiniteRefinement Q T E H) (p : Coord→EdgeMetric Coord) (φ : Coord→ℝ)
    (hφ : Continuous φ) (z : ∀ n,H n→Ref 2) (L K C : ℝ)
    (hL : 0≤L) (hK : 0≤K) (hC : 0≤C) (lip : ∀ x y,|φ x-φ y|≤L*‖x-y‖)
    (a : ℕ→ℝ) (ha : ∀ n,0≤a n) (hs : ∀ n q,(R.cell n q).S.h≤a n)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (sample_in_triangle : ∀ n h,z n h∈solid 2)
    (defect_size : ∀ n h,|(R.registry n).defect p h|≤K*((R.registry n).localHingeScale h)^2)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U) (n : ℕ) :
    |R.sampledLinearHingeSum p φ z n-R.testedLinearHingeSum p φ n|≤
      adaptiveQuadratureConst L K*(a n*(physicalAdaptiveCountConstant C*(volume : Measure Coord).real U)) := by
  have h5 := (physical_registered_adaptive_four_five (R.registry n) (R.face n)
    (R.interiors_disjoint n) (a n) C (ha n) hC (hs n) (shape n)).2
  have hV : (volume : Measure Coord).real (R.domain n)≤(volume : Measure Coord).real U :=
    measureReal_mono (scope n) hU.measure_lt_top.ne
  have h5' : (∑ h : H n,((R.registry n).localHingeScale h)^5)≤
      a n*(physicalAdaptiveCountConstant C*(volume : Measure Coord).real U) :=
    h5.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hV (physicalAdaptiveCountConstant_nonneg C)) (ha n))
  unfold PhysicalFiniteRefinement.sampledLinearHingeSum PhysicalFiniteRefinement.testedLinearHingeSum
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑ h : H n,adaptiveQuadratureConst L K*((R.registry n).localHingeScale h)^5 :=
      Finset.sum_le_sum (fun h _ => actual_local_hinge_quadrature (R.registry n) h p φ hφ (z n h)
        (sample_in_triangle n h) L K hL hK lip (defect_size n h))
    _=adaptiveQuadratureConst L K*(∑ h : H n,((R.registry n).localHingeScale h)^5) := by rw [Finset.mul_sum]
    _≤_ := mul_le_mul_of_nonneg_left h5' (adaptiveQuadratureConst_nonneg L K hL hK)

theorem physical_adaptive_sampled_linearized_weak_limit
    [∀ n,Fintype (Q n)] [∀ n,Fintype (T n)] [∀ n,Fintype (E n)] [∀ n,Fintype (H n)]
    [∀ n,DecidableEq (Q n)] [∀ n,DecidableEq (H n)]
    (R : PhysicalFiniteRefinement Q T E H) (patch : Set Coord) (φ : Coord→ℝ)
    (L C : ℝ) (hL : 0≤L) (hC : 0≤C)
    (A : PhysicalRefinementTest R patch φ C) (p : Coord→EdgeMetric Coord)
    (hp : Continuous p) (hComp : ∀ i j : Fin 4,ContDiff ℝ 2 (fun x => p x (axis i) (axis j)))
    (hSym : ∀ x u v,p x u v=p x v u) (hLip : metricLipschitzOn p patch L)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (z : ∀ n,H n→Ref 2) (Lt K : ℝ) (hLt : 0≤Lt) (hK : 0≤K)
    (lip_test : ∀ x y, |φ x-φ y|≤Lt*‖x-y‖)
    (sample_in_triangle : ∀ n h,z n h∈solid 2)
    (defect_size : ∀ n h, |(R.registry n).defect p h|≤K*((R.registry n).localHingeScale h)^2)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U) :
    Tendsto (R.sampledLinearHingeSum p φ z) atTop
      (𝓝 (invariantVolumeFactor*
        (∫ x,classicalFlatScalar inverseBackground (fun y i j => p y (axis i) (axis j)) x*φ x))) := by
  let d := fun n => R.sampledLinearHingeSum p φ z n-R.testedLinearHingeSum p φ n
  have hErr (n : ℕ) := physical_adaptive_sampled_hinge_error R p φ hφ.continuous z Lt K C
    hLt hK hC lip_test A.maxScale A.scale_nonnegative A.cell_scale_bound A.inverse_shape_bound
    sample_in_triangle defect_size U hU scope n
  have hZ : Tendsto d atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    let c := adaptiveQuadratureConst Lt K
    let D := physicalAdaptiveCountConstant C*(volume : Measure Coord).real U
    have hC₁ : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
    have hD₁ : Tendsto (fun _ : ℕ => D) atTop (𝓝 D) := tendsto_const_nhds
    exact squeeze_zero (fun _ => abs_nonneg _) hErr (by
      simpa only [zero_mul,mul_zero,c,D] using hC₁.mul (A.scale_tends_zero.mul hD₁))
  have hW := physical_bulk_linearized_weak_limit R patch φ L C hL hC A p hp hComp hSym hLip hφ hc
  convert hZ.add hW using 1
  · funext n
    simp [d]
  · simp


structure PhysicalAdaptiveTaylorScope (R : PhysicalFiniteRefinement Q T E H)
    (p : Coord→EdgeMetric Coord) (z : ∀ n,H n→Ref 2) (M N κ : ℝ) where
  localPatch : ∀ n,H n→Set Coord
  convex : ∀ n h,Convex ℝ (localPatch n h)
  ball_in_patch : ∀ n h e,e∈(R.registry n).walk h →
    closedBall ((R.registry n).A e.1).future.base ((R.registry n).A e.1).future.h⊆localPatch n h ∧
    closedBall ((R.registry n).A e.1).past.base ((R.registry n).A e.1).past.h⊆localPatch n h
  normal_bound : ∀ n h e,e∈(R.registry n).walk h → ‖((R.registry n).A e.1).normal‖≤M
  conormal_bound : ∀ n h e,e∈(R.registry n).walk h → ‖((R.registry n).A e.1).facet.triangleConormal e.2‖≤N
  residual_continuity : ∀ n h,Continuous (affineTaylorResidual p (R.hingeSample z n h))
  component_drift : ∀ n h u v x,x∈localPatch n h →
    ‖fderiv ℝ (fun y => p y u v) x-fderiv ℝ (fun y => p y u v) (R.hingeSample z n h)‖≤
      κ*(R.registry n).localHingeScale h*‖u‖*‖v‖

/-- Source's actual registered physical affine cancellation + local
quadrature, but without the global max-scale counting shortcut. -/
theorem physical_adaptive_sampled_from_affine_cancellation
    [∀ n,Fintype (Q n)] [∀ n,Fintype (T n)] [∀ n,Fintype (E n)] [∀ n,Fintype (H n)]
    [∀ n,DecidableEq (Q n)] [∀ n,DecidableEq (H n)]
    (R : PhysicalFiniteRefinement Q T E H) (patch : Set Coord) (φ : Coord→ℝ)
    (Ash : UniformCausalShape R) (L C : ℝ) (hL : 0≤L) (hC : 0≤C)
    (A : PhysicalRefinementTest R patch φ C) (p : Coord→EdgeMetric Coord)
    (hp : ContDiff ℝ 2 p) (hSym : ∀ x u v,p x u v=p x v u)
    (hLip : metricLipschitzOn p patch L) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (z : ∀ n,H n→Ref 2) (M N κ Lt : ℝ) (hM : 0≤M) (hN : 0≤N) (hκ : 0≤κ) (hLt : 0≤Lt)
    (geom : PhysicalAdaptiveTaylorScope R p z M N κ)
    (lip_test : ∀ x y,|φ x-φ y|≤Lt*‖x-y‖)
    (sample_in_triangle : ∀ n h,z n h∈solid 2)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U) :
    Tendsto (R.sampledLinearHingeSum p φ z) atTop
      (𝓝 (invariantVolumeFactor*
        (∫ x,classicalFlatScalar inverseBackground (fun y i j => p y (axis i) (axis j)) x*φ x))) := by
  let K := (Ash.maxStar:ℝ)*(48*κ*C^2*M*N)
  have hK : 0≤K := by unfold K; positivity
  have hComponents (i j : Fin 4) : ContDiff ℝ 2 (fun x => p x (axis i) (axis j)) := by
    let eval := (ContinuousLinearMap.apply ℝ ℝ (axis j)).comp
      (ContinuousLinearMap.apply ℝ (Coord→L[ℝ] ℝ) (axis i))
    change ContDiff ℝ 2 (eval ∘ p)
    exact eval.contDiff.comp hp
  apply physical_adaptive_sampled_linearized_weak_limit R patch φ L C hL hC A p hp.continuous
    hComponents hSym hLip hφ hc z Lt K hLt hK lip_test sample_in_triangle _ U hU scope
  intro n h
  let D := R.registry n
  have hLocal := (R.face n).actualAdaptiveHingeGeometry D h (z n h) (sample_in_triangle n h)
    (geom.localPatch n h) C M N hC hM hN (A.inverse_shape_bound n) (geom.ball_in_patch n h)
    (geom.normal_bound n h) (geom.conormal_bound n h)
  have hd := hp.differentiable (by norm_num)
  have hb := physical_linear_defect_scale_two D h p (R.hingeSample z n h) (geom.localPatch n h)
    (D.localHingeScale h) C M N κ hLocal hκ (geom.convex n h) hp.continuous (geom.residual_continuity n h)
    (hd _) (fun x _ => hd x) (geom.component_drift n h) hSym
  have h48 : 0≤48*κ*C^2*M*N := by positivity
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Ash.star_bound n h)) h48) (sq_nonneg _))

end
end SAQG.Sections.Gravity.ReggeInterpolation
