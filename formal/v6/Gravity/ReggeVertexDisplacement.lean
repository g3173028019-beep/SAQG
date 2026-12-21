import Gravity.ReggeRestContraction
import Gravity.GeometricFacetNormal
import Gravity.FlatDevelopedJet

/-! A single displacement of the actual registered vertices interpolates
to an affine Jacobian on every physical 4-cell. The induced symmetric
metric variation is exactly the Regge interpolant of the moved-edge
moments. The trace of the *full* displacement Jacobian (not just its
symmetric part) agrees on every common tetrahedron. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators ContDiff Topology Interval
noncomputable section
set_option maxHeartbeats 750000

def AffineCell.vertexJacobian (S : AffineCell) (ξ : Coord → Coord) : Coord →L[ℝ] Coord :=
  ∑ i : Fin 4, (S.h⁻¹ • ((ContinuousLinearMap.proj i : Coord →L[ℝ] ℝ).comp
    S.frame.symm.toContinuousLinearMap)).smulRight (ξ (S.vertex (some i))-ξ (S.vertex none))

theorem AffineCell.vertexJacobian_apply (S : AffineCell) (ξ : Coord → Coord) (x : Coord) :
    S.vertexJacobian ξ x=
      ∑ i : Fin 4,S.directionCoeffs x i • (ξ (S.vertex (some i))-ξ (S.vertex none)) := by
  let M (i : Fin 4) := (S.h⁻¹ • ((ContinuousLinearMap.proj i : Coord →L[ℝ] ℝ).comp
    S.frame.symm.toContinuousLinearMap)).smulRight (ξ (S.vertex (some i))-ξ (S.vertex none))
  change (∑ i : Fin 4, M i).toLinearMap x=_
  rw [ContinuousLinearMap.toLinearMap_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (S.h⁻¹*(S.frame.symm x) i) • (ξ (S.vertex (some i))-ξ (S.vertex none)) =
    ((S.frame.symm x) i/S.h) • (ξ (S.vertex (some i))-ξ (S.vertex none))
  rw [div_eq_mul_inv,mul_comm]

theorem AffineCell.coeffs_physical_axis (S : AffineCell) (h : 0<S.h) (i j : Fin 4) :
    S.directionCoeffs (S.physicalLinear (refAxis i)) j=refAxis i j := by
  unfold AffineCell.directionCoeffs
  change S.frame.symm (S.h • S.frame (refAxis i)) j/S.h=_
  rw [map_smul,ContinuousLinearEquiv.symm_apply_apply]
  change S.h*refAxis i j/S.h=_
  rw [mul_comm S.h,mul_div_cancel_right₀ _ h.ne']

theorem AffineCell.physical_spoke (S : AffineCell) (i : Fin 4) :
    S.vertex (some i)-S.vertex none=S.physicalLinear (refAxis i) := by
  rw [S.side_vector]
  simp [AffineCell.dir,refVertex,AffineCell.physicalLinear] <;> rfl

theorem AffineCell.vertexJacobian_spoke (S : AffineCell) (h : 0<S.h)
    (ξ : Coord → Coord) (i : Vtx) :
    S.vertexJacobian ξ (S.vertex i-S.vertex none)=ξ (S.vertex i)-ξ (S.vertex none) := by
  cases i with
  | none => simp
  | some k =>
      rw [S.physical_spoke,S.vertexJacobian_apply]
      simp_rw [S.coeffs_physical_axis h]
      simp [refAxis,ite_smul]

theorem AffineCell.vertexJacobian_edge (S : AffineCell) (h : 0<S.h)
    (ξ : Coord → Coord) (i j : Vtx) :
    S.vertexJacobian ξ (S.vertex j-S.vertex i)=ξ (S.vertex j)-ξ (S.vertex i) := by
  rw [show S.vertex j-S.vertex i=(S.vertex j-S.vertex none)-(S.vertex i-S.vertex none) by abel,
    map_sub,S.vertexJacobian_spoke h,S.vertexJacobian_spoke h]
  abel

theorem AdjacentSpacelikeFacet.positive_cell_scales (A : AdjacentSpacelikeFacet) :
    0<A.future.h ∧ 0<A.past.h := by
  have fbase : A.facet.base=A.future.vertex (A.futureVertex none) := by
    simpa [SpacelikeAffineFacet.embed,simplexRefVertex] using A.future_geometry none
  have pbase : A.facet.base=A.past.vertex (A.pastVertex none) := by
    simpa [SpacelikeAffineFacet.embed,simplexRefVertex] using A.past_geometry none
  constructor
  · by_contra h
    have hz : A.future.h=0 := le_antisymm (le_of_not_gt h) A.future.h_nonneg
    obtain ⟨v,hv⟩ := A.futureSide
    rw [fbase] at hv
    simp only [AffineCell.vertex,hz,zero_smul,add_zero,sub_self,←flatPair_apply,map_zero] at hv
    exact (lt_irrefl 0) hv
  · by_contra h
    have hz : A.past.h=0 := le_antisymm (le_of_not_gt h) A.past.h_nonneg
    obtain ⟨v,hv⟩ := A.pastSide
    rw [pbase] at hv
    simp only [AffineCell.vertex,hz,zero_smul,add_zero,sub_self,←flatPair_apply,map_zero] at hv
    exact (lt_irrefl 0) hv

theorem AdjacentSpacelikeFacet.vertexJacobian_same_trace (A : AdjacentSpacelikeFacet)
    (ξ : Coord → Coord) (u : Ref 3) :
    A.future.vertexJacobian ξ (A.facet.tangent u)=A.past.vertexJacobian ξ (A.facet.tangent u) := by
  have h := A.positive_cell_scales
  have hp : A.facet.tangent u=tangentialVector (A.past.vertex ∘ A.pastVertex) u := by
    rw [A.tangent_is_true_span]
    unfold tangentialVector
    simp only [Function.comp_apply,A.same_vertices]
  conv_lhs => rw [A.tangent_is_true_span]
  conv_rhs => rw [hp]
  simp only [tangentialVector,Function.comp_apply,map_sum,map_smul]
  simp_rw [A.future.vertexJacobian_edge h.1 ξ,A.past.vertexJacobian_edge h.2 ξ,A.same_vertices]

def displacementStrain (D : Coord →L[ℝ] Coord) : LinearMap.BilinForm ℝ Coord :=
  flatPair.comp D.toLinearMap LinearMap.id+flatPair.comp LinearMap.id D.toLinearMap

theorem displacementStrain_apply (D : Coord →L[ℝ] Coord) (u v : Coord) :
    displacementStrain D u v=flatPair (D u) v+flatPair u (D v) := rfl

theorem displacementStrain_symm (D : Coord →L[ℝ] Coord) (u v : Coord) :
    displacementStrain D u v=displacementStrain D v u := by
  simp only [displacementStrain_apply]
  rw [flatPair_comm (D u) v,flatPair_comm u (D v),add_comm]

theorem bilinear_eq_from_physical_edges (S : AffineCell) (h : 0<S.h)
    (P Q : LinearMap.BilinForm ℝ Coord)
    (hp : ∀ u v,P u v=P v u) (hq : ∀ u v,Q u v=Q v u)
    (he : ∀ i j : Vtx,
      P (S.vertex j-S.vertex i) (S.vertex j-S.vertex i)=
      Q (S.vertex j-S.vertex i) (S.vertex j-S.vertex i)) (u v : Coord) : P u v=Q u v := by
  let e := fun i : Fin 4 => S.physicalLinear (refAxis i)
  have hdiag (i : Fin 4) : P (e i) (e i)=Q (e i) (e i) := by
    simpa only [S.physical_spoke,e] using he none (some i)
  have hside (i j : Fin 4) : S.vertex (some j)-S.vertex (some i)=e j-e i := by
    change _=S.physicalLinear (refAxis j)-S.physicalLinear (refAxis i)
    rw [←S.physical_spoke,←S.physical_spoke]
    abel
  have hpair (i j : Fin 4) : P (e i) (e j)=Q (e i) (e j) := by
    have hz := he (some i) (some j)
    rw [hside] at hz
    simp only [map_sub,LinearMap.sub_apply] at hz
    rw [hp (e j) (e i),hq (e j) (e i),hdiag j,hdiag i] at hz
    linarith
  let U := fun q : Coord => ∑ i : Fin 4,S.directionCoeffs q i • e i
  have hU (q : Coord) : U q=q := S.direction_expansion h q
  calc
    P u v=P (U u) (U v) := by rw [hU u,hU v]
    _=Q (U u) (U v) := by
      simp only [U,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hpair]
    _=Q u v := by rw [hU u,hU v]

def VertexEdgeStrain (S : AffineCell) (p : Coord → EdgeMetric Coord) (ξ : Coord → Coord) : Prop :=
  ∀ i j : Vtx, physicalMoment S p i j=
    2*flatPair (ξ (S.vertex j)-ξ (S.vertex i)) (S.vertex j-S.vertex i)

theorem interp_of_vertex_strain (S : AffineCell) (h : 0<S.h)
    (p : Coord → EdgeMetric Coord) (ξ : Coord → Coord) (hξ : VertexEdgeStrain S p ξ)
    (u v : Coord) :
    interpBilinear S p u v=displacementStrain (S.vertexJacobian ξ) u v := by
  apply bilinear_eq_from_physical_edges S h _ _
    (interpBilinear_symm S p) (displacementStrain_symm _)
  intro i j
  rw [interpolant_physical_edge,displacementStrain_apply,S.vertexJacobian_edge h,
    flatPair_comm (S.vertex j-S.vertex i),hξ]
  ring

private theorem coordCLM_add_eval {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f g : Coord →L[ℝ] Y) (x : Coord) : (f+g) x=f x+g x := rfl

private theorem coordCLM_smul_eval {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : ℝ) (f : Coord →L[ℝ] Y) (x : Coord) : (a • f) x=a • f x := rfl

def actualAffineStrain (K : EdgeMetric Coord) (B : FlatDevelopedJet.LinearStrain) (c : Coord) :
    Coord → EdgeMetric Coord :=
  fun x => K+B (x-c)

def actualAffineVertexMove (K : EdgeMetric Coord) (B : FlatDevelopedJet.LinearStrain) (c : Coord) :
    Coord → Coord :=
  fun x => (1/2:ℝ) • flatDual (K x).toLinearMap + FlatDevelopedJet.quadMove B (x-c)

/-- Both the constant and first spatial Taylor coefficient are a single
actual displacement field on the vertices, not independent rates on
the incident reconstructions. -/
theorem actual_affine_is_vertex_strain (S : AffineCell)
    (K : EdgeMetric Coord) (B : FlatDevelopedJet.LinearStrain) (c : Coord)
    (hB : ∀ x u v, B x u v=B x v u) :
    VertexEdgeStrain S (actualAffineStrain K B c) (actualAffineVertexMove K B c) := by
  intro i j
  let x := S.vertex i
  let y := S.vertex j
  let e := y-x
  have he : x-c+e=y-c := by unfold e; abel
  have hMove :
      2*lorentz (FlatDevelopedJet.quadMove B (y-c)-FlatDevelopedJet.quadMove B (x-c)) e=
        B (x-c) e e+B e e e/2 := by
    have h1 := FlatDevelopedJet.movedLength_derivative B (x-c) (y-c) hB
    have h2 := (FlatDevelopedJet.movedLength_polynomial B (x-c) (y-c))
    have he' : y-c-(x-c)=e := by unfold e; abel
    simp only [he'] at h1 h2
    let w := FlatDevelopedJet.quadMove B (y-c)-FlatDevelopedJet.quadMove B (x-c)
    have hpoly : FlatDevelopedJet.movedLength B (x-c) (y-c)=fun t =>
        lorentz e e+t*(2*lorentz w e)+t^2*lorentz w w := funext h2
    have hDer : HasDerivAt (fun t : ℝ =>
        lorentz e e+t*(2*lorentz w e)+t^2*lorentz w w) (2*lorentz w e) 0 := by
      convert (((hasDerivAt_id (0:ℝ)).mul_const (2*lorentz w e)).const_add (lorentz e e)).add
        (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (lorentz w w)) using 1
      · funext t; rfl
      · norm_num [id]
    rw [hpoly] at h1
    exact hDer.unique h1
  have hMoment : physicalMoment S (actualAffineStrain K B c) i j =
      K e e+B (x-c) e e+B e e e/2 := by
    unfold physicalMoment
    have hfn (t : ℝ) : actualAffineStrain K B c (S.along i j t) e e=
        (K e e+B (x-c) e e)+t*(B e e e) := by
      have xx : S.along i j t-c=x-c+t • e := by change (x+t • e)-c=x-c+t • e; abel
      simp only [actualAffineStrain,xx,map_add,map_smul,coordCLM_add_eval,
        coordCLM_smul_eval,smul_eq_mul]
      ring
    change (∫ t in (0:ℝ)..1, actualAffineStrain K B c (S.along i j t) e e)=_
    simp_rw [hfn]
    have hc : IntervalIntegrable (fun _ : ℝ => K e e+B (x-c) e e) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have hl : IntervalIntegrable (fun t : ℝ => t*(B e e e)) volume 0 1 :=
      (continuous_id.mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hc hl,intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const,integral_id]
    norm_num <;> ring
  rw [hMoment]
  change _=2*flatPair (actualAffineVertexMove K B c y-actualAffineVertexMove K B c x) e
  have h0 : K y e-K x e=K e e := by
    change _=K (y-x) e
    exact (congrArg (fun f : Coord →L[ℝ] ℝ => f e) (map_sub K y x)).symm
  have hb :
      2*(flatPair (FlatDevelopedJet.quadMove B (y-c)) e-flatPair (FlatDevelopedJet.quadMove B (x-c)) e)=
        B (x-c) e e+B e e e/2 := by
    rw [←LinearMap.sub_apply,←map_sub,flatPair_apply]
    exact hMove
  have hov :
      2*flatPair (actualAffineVertexMove K B c y-actualAffineVertexMove K B c x) e=
      2*((1/2:ℝ)*K y e+flatPair (FlatDevelopedJet.quadMove B (y-c)) e-
        ((1/2:ℝ)*K x e+flatPair (FlatDevelopedJet.quadMove B (x-c)) e)) := by
    simp only [actualAffineVertexMove,map_add,LinearMap.add_apply,map_sub,LinearMap.sub_apply,
      map_smul,LinearMap.smul_apply,smul_eq_mul,flatDual_pair]
    rfl
  rw [hov]
  linear_combination -h0-hb

end
end SAQG.Sections.Gravity.ReggeInterpolation
