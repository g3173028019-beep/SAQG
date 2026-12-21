import Gravity.ReggeAffineGaugeCancel
import Gravity.ReggePhysicalWeakLimit
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! The actual closed linearized defect is O(a²): subtract the physical
affine Taylor strain, which is annihilated by a true vertex gauge, and
bound the residual by shape-regular interpolation at the same anchor.
Constants are geometric operator, normal, scale, and incidence bounds;
the desired defect order is not a premise. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000

private theorem edgeAddEval (p q : EdgeMetric Coord) (u v : Coord) :
    (p+q) u v=p u v+q u v := rfl

private theorem edgeSubEval (p q : EdgeMetric Coord) (u v : Coord) :
    (p-q) u v=p u v-q u v := rfl

theorem affineCell_moment_sub (S : AffineCell) (p q : Coord → EdgeMetric Coord)
    (hp : Continuous p) (hq : Continuous q) (i j : Vtx) :
    moment S (fun x => p x-q x) i j=moment S p i j-moment S q i j := by
  let e := S.dir i j
  have he (g : Coord → EdgeMetric Coord) (hg : Continuous g) :
      IntervalIntegrable (fun t => g (S.along i j t) e e) volume 0 1 :=
    (((hg.comp (S.along_continuous i j)).clm_apply continuous_const).clm_apply
      continuous_const).intervalIntegrable _ _
  unfold moment
  simp only [edgeSubEval]
  exact intervalIntegral.integral_sub (he p hp) (he q hq)

theorem affineCell_interpolant_sub (S : AffineCell) (p q : Coord → EdgeMetric Coord)
    (hp : Continuous p) (hq : Continuous q) (u v : Coord) :
    interpolant S (fun x => p x-q x) u v=interpolant S p u v-interpolant S q u v := by
  have h (i j : Fin 4) : coefficients S (fun x => p x-q x) i j=
      coefficients S p i j-coefficients S q i j := by
    unfold coefficients
    simp only [affineCell_moment_sub S p q hp hq]
    ring
  unfold interpolant
  simp_rw [h,sub_mul,←Finset.sum_sub_distrib]

theorem PlaneIncidence.transition_sub {P : PhysicalNormalPlane} (X : PlaneIncidence P)
    (p q : Coord → EdgeMetric Coord) (hp : Continuous p) (hq : Continuous q) :
    X.transition (fun x => p x-q x)=X.transition p-X.transition q := by
  have h := X.transition_physical_jump (fun x => p x-q x)
  have h₀ := X.transition_physical_jump p
  have h₁ := X.transition_physical_jump q
  simp only [AdjacentSpacelikeFacet.jumpForm,LinearMap.sub_apply] at h h₀ h₁
  change 2*(-X.transition (fun x => p x-q x))=
    interpolant X.A.future (fun x => p x-q x) X.A.normal X.conormal-
    interpolant X.A.past (fun x => p x-q x) X.A.normal X.conormal at h
  simp only [affineCell_interpolant_sub _ p q hp hq] at h
  change 2*(-X.transition p)=interpolant X.A.future p X.A.normal X.conormal-
    interpolant X.A.past p X.A.normal X.conormal at h₀
  change 2*(-X.transition q)=interpolant X.A.future q X.A.normal X.conormal-
    interpolant X.A.past q X.A.normal X.conormal at h₁
  linarith

theorem PhysicalDevelopedRegistry.defect_as_list {T H : Type}
    (D : PhysicalDevelopedRegistry T H) (p : Coord → EdgeMetric Coord) (h : H) :
    D.defect p h= -(((D.walk h).map fun e => (D.incidence e).transition p).sum) := by
  unfold PhysicalDevelopedRegistry.defect PhysicalDevelopedRegistry.holonomy
  rw [developedAlong_is_boost]
  simp [boostJet,addNV]

private theorem list_sum_sub {E : Type} (es : List E) (p q : E→ℝ) :
    (es.map (fun e => p e-q e)).sum=(es.map p).sum-(es.map q).sum := by
  induction es with
  | nil => simp
  | cons e es ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem PhysicalDevelopedRegistry.defect_sub {T H : Type}
    (D : PhysicalDevelopedRegistry T H) (p q : Coord → EdgeMetric Coord)
    (hp : Continuous p) (hq : Continuous q) (h : H) :
    D.defect (fun x => p x-q x) h=D.defect p h-D.defect q h := by
  simp only [D.defect_as_list]
  simp_rw [PlaneIncidence.transition_sub _ p q hp hq,list_sum_sub]
  ring

def affineTaylorAt (p : Coord → EdgeMetric Coord) (c x : Coord) : EdgeMetric Coord :=
  actualAffineStrain (p c) (fderiv ℝ p c) c x

def affineTaylorResidual (p : Coord → EdgeMetric Coord) (c x : Coord) : EdgeMetric Coord :=
  p x-affineTaylorAt p c x


theorem affineTaylorAt_continuous (p : Coord → EdgeMetric Coord) (c : Coord) :
    Continuous (affineTaylorAt p c) := by
  have hTrans : LipschitzWith 1 (fun f : EdgeMetric Coord => p c+f) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
    have hh : (p c+x)-(p c+y)=x-y := by
      apply ContinuousLinearMap.ext; intro u
      apply ContinuousLinearMap.ext; intro v
      simp only [edgeSubEval,edgeAddEval]
      ring
    rw [hh]
  exact hTrans.continuous.comp ((fderiv ℝ p c).continuous.comp
    (continuous_id.sub continuous_const))

theorem affineTaylorResidual_zero (p : Coord → EdgeMetric Coord) (c : Coord) :
    affineTaylorResidual p c c=0 := by
  rw [affineTaylorResidual,affineTaylorAt,actualAffineStrain,sub_self,map_zero]
  apply ContinuousLinearMap.ext; intro u
  apply ContinuousLinearMap.ext; intro v
  simp only [edgeSubEval,edgeAddEval]
  change p c u v-(p c u v+0)=0
  ring


theorem affineTaylorResidual_component_fderiv
    (p : Coord → EdgeMetric Coord) (c x u v : Coord)
    (hc : DifferentiableAt ℝ p c) (hx : DifferentiableAt ℝ p x) :
    HasFDerivAt (fun y => affineTaylorResidual p c y u v)
      (fderiv ℝ (fun y => p y u v) x-fderiv ℝ (fun y => p y u v) c) x := by
  let G : EdgeMetric Coord →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (Coord →L[ℝ] ℝ) u)
  let F := G.comp (fderiv ℝ p c)
  have hF : F=fderiv ℝ (fun y => p y u v) c := by
    apply ContinuousLinearMap.ext
    intro y
    exact (FlatDevelopedJet.twice_eval_fderiv p c y u v hc).symm
  have hAff : HasFDerivAt (fun y => affineTaylorAt p c y u v) F x := by
    have hh := (F.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)).const_add (p c u v)
    change HasFDerivAt (fun y => p c u v+F (y-c)) F x
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using hh
  have hP : DifferentiableAt ℝ (fun y => p y u v) x := by
    change DifferentiableAt ℝ (G ∘ p) x
    exact G.differentiableAt.comp x hx
  rw [←hF]
  convert hP.hasFDerivAt.sub hAff using 1
  funext y
  exact edgeSubEval (p y) (affineTaylorAt p c y) u v

theorem affineTaylorResidual_lipschitz (p : Coord → EdgeMetric Coord) (c : Coord)
    (D : Set Coord) (L : ℝ) (hL : 0≤L) (hD : Convex ℝ D)
    (hc : DifferentiableAt ℝ p c) (hd : ∀ x∈D, DifferentiableAt ℝ p x)
    (hb : ∀ u v, ∀ x∈D,
      ‖fderiv ℝ (fun y => p y u v) x-fderiv ℝ (fun y => p y u v) c‖≤L*‖u‖*‖v‖) :
    metricLipschitzOn (affineTaylorResidual p c) D L := by
  apply metricLipschitzOn_of_derivative _ _ _ hD hL
  · intro u v x hx
    exact (affineTaylorResidual_component_fderiv p c x u v hc (hd x hx)).differentiableAt
  · intro u v x hx
    rw [(affineTaylorResidual_component_fderiv p c x u v hc (hd x hx)).fderiv]
    exact hb u v x hx

theorem PhysicalDevelopedRegistry.defect_eq_affineTaylorResidual {T H : Type}
    (D : PhysicalDevelopedRegistry T H) (p : Coord → EdgeMetric Coord) (c : Coord) (h : H)
    (hp : Continuous p) (hd : DifferentiableAt ℝ p c) (sym : ∀ x u v,p x u v=p x v u) :
    D.defect p h=D.defect (affineTaylorResidual p c) h := by
  have hsym := FlatDevelopedJet.metric_fderiv_symmetric p c hd sym
  have hzero : D.defect (affineTaylorAt p c) h=0 :=
    D.defect_annihilates_actual_affine (p c) (fderiv ℝ p c) c hsym h
  change _=D.defect (fun x => p x-affineTaylorAt p c x) h
  rw [D.defect_sub _ _ hp (affineTaylorAt_continuous p c),hzero,sub_zero]

private theorem abs_list_sum_bound {E : Type} (es : List E) (f : E→ℝ)
    (C : ℝ) (hb : ∀ e∈es, |f e|≤C) : |(es.map f).sum|≤(es.length : ℝ)*C := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have hh := (abs_add_le (f e) (es.map f).sum).trans
      (add_le_add (hb e (by simp)) (ih (fun e hn => hb e (by simp [hn]))))
    linarith

structure LocalPhysicalHingeScale {T H : Type} (D : PhysicalDevelopedRegistry T H)
    (h : H) (c : Coord) (patch : Set Coord) (a C M N : ℝ) where
  scale_nonnegative : 0≤a
  shape_nonnegative : 0≤C
  normals_nonnegative : 0≤M
  conormals_nonnegative : 0≤N
  cell_scale : ∀ e ∈ D.walk h, (D.A e.1).future.h≤a ∧ (D.A e.1).past.h≤a
  inverse_shape : ∀ e ∈ D.walk h,
    ‖((D.A e.1).future.frame.symm : Coord →L[ℝ] Coord)‖≤C ∧
    ‖((D.A e.1).past.frame.symm : Coord →L[ℝ] Coord)‖≤C
  anchor_in_ball : ∀ e ∈ D.walk h,
    c∈Metric.closedBall (D.A e.1).future.base (D.A e.1).future.h ∧
    c∈Metric.closedBall (D.A e.1).past.base (D.A e.1).past.h
  ball_in_patch : ∀ e ∈ D.walk h,
    Metric.closedBall (D.A e.1).future.base (D.A e.1).future.h⊆patch ∧
    Metric.closedBall (D.A e.1).past.base (D.A e.1).past.h⊆patch
  normal_bound : ∀ e ∈ D.walk h, ‖(D.A e.1).normal‖≤M
  conormal_bound : ∀ e ∈ D.walk h, ‖(D.A e.1).facet.triangleConormal e.2‖≤N

theorem physical_linear_defect_scale_two {T H : Type}
    (D : PhysicalDevelopedRegistry T H) (h : H) (p : Coord → EdgeMetric Coord)
    (c : Coord) (patch : Set Coord) (a C M N κ : ℝ)
    (geom : LocalPhysicalHingeScale D h c patch a C M N)
    (hκ : 0≤κ) (hD : Convex ℝ patch) (hp : Continuous p)
    (hRC : Continuous (affineTaylorResidual p c)) (hc : DifferentiableAt ℝ p c)
    (hd : ∀ x∈patch, DifferentiableAt ℝ p x)
    (hb : ∀ u v, ∀ x∈patch,
      ‖fderiv ℝ (fun y => p y u v) x-fderiv ℝ (fun y => p y u v) c‖≤κ*a*‖u‖*‖v‖)
    (sym : ∀ x u v,p x u v=p x v u) :
    |D.defect p h|≤((D.walk h).length : ℝ)*(48*κ*C^2*M*N)*a^2 := by
  let r := affineTaylorResidual p c
  rw [D.defect_eq_affineTaylorResidual p c h hp hc sym,D.defect_as_list,abs_neg]
  have hrL : metricLipschitzOn r patch (κ*a) :=
    affineTaylorResidual_lipschitz p c patch _ (mul_nonneg hκ geom.scale_nonnegative) hD hc hd hb
  have hrC : Continuous r := hRC
  have hrSym (x u v : Coord) : r x u v=r x v u := by
    have hsym := FlatDevelopedJet.metric_fderiv_symmetric p c hc sym
    simp only [r,affineTaylorResidual,affineTaylorAt,actualAffineStrain,
      edgeAddEval,edgeSubEval]
    rw [sym x u v,sym c u v,hsym (x-c) u v]
  have hr0 : r c=0 := affineTaylorResidual_zero p c
  have hk : 0≤κ*a := mul_nonneg hκ geom.scale_nonnegative
  have htest (e : T×TriangleLabel) (he : e∈D.walk h) :
      |(D.incidence e).transition r|≤(48*κ*C^2*M*N)*a^2 := by
    let X := D.incidence e
    let u := X.A.normal
    let v := X.conormal
    let B := 48*κ*C^2*M*N*a^2
    have hm (S : AffineCell) (hs : S.h≤a) (hi : ‖(S.frame.symm : Coord →L[ℝ] Coord)‖≤C)
        (ha : c∈Metric.closedBall S.base S.h) (hr : Metric.closedBall S.base S.h⊆patch) :
        |interpBilinear S r u v|≤B := by
      have hE := interpolant_pointwise_error S r patch (κ*a) C hk geom.shape_nonnegative
        hi hrL hrC hrSym hr c ha u v
      rw [hr0] at hE
      change |interpolant S r u v-0|≤_ at hE
      rw [sub_zero] at hE
      change |interpolant S r u v|≤_
      apply hE.trans
      have hF : 0≤48*(κ*a)*C^2 := by positivity
      have hfv : 0≤48*(κ*a)*C^2*a := mul_nonneg hF geom.scale_nonnegative
      calc
        _ ≤ (48*(κ*a)*C^2)*a*M*N :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs hF)
            (geom.normal_bound e he) (norm_nonneg _) hfv) (geom.conormal_bound e he)
            (norm_nonneg _) (mul_nonneg hfv geom.normals_nonnegative)
        _ = B := by unfold B; ring
    have hF := hm X.A.future (geom.cell_scale e he).1 (geom.inverse_shape e he).1
      (geom.anchor_in_ball e he).1 (geom.ball_in_patch e he).1
    have hP := hm X.A.past (geom.cell_scale e he).2 (geom.inverse_shape e he).2
      (geom.anchor_in_ball e he).2 (geom.ball_in_patch e he).2
    have hJ := X.transition_physical_jump r
    have hAbs := congrArg abs hJ
    simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),abs_neg,
      AdjacentSpacelikeFacet.jumpForm,LinearMap.sub_apply] at hAbs
    change 2*|X.transition r|=|interpBilinear X.A.future r u v-interpBilinear X.A.past r u v| at hAbs
    have hbnd := (abs_sub _ _).trans (add_le_add hF hP)
    change |X.transition r|≤B
    linarith
  have hh := abs_list_sum_bound (D.walk h) (fun e => (D.incidence e).transition r)
    ((48*κ*C^2*M*N)*a^2) htest
  exact hh.trans_eq (by ring)

end
end SAQG.Sections.Gravity.ReggeInterpolation
