import Gravity.Section08FrozenMovingCycle
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Affine strain cancellation at the actual frozen constant metric
selected at the hinge, rather than only at the starting Minkowski
coordinate metric. The moved vertices use the inverse of that very
metric and the true affine strain, not a fitted data direction. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped BigOperators Topology Matrix ContDiff
noncomputable section
set_option maxHeartbeats 1750000

variable {I : Type} [Fintype I] {P : PhysicalNormalPlane}

def frozenCovectorMatrix (g : EdgeMetric Coord) : NormalFrameMatrix :=
  Matrix.of fun i j=>g (axis j) (axis i)

def frozenRaiseFlat (g : EdgeMetric Coord) (w : Coord) : Coord :=
  (physicalHingeFrameInv (frozenCovectorMatrix g)).mulVec (fun i=>flatPair w (axis i))

theorem frozenCovectorMatrix_mulVec (g : EdgeMetric Coord) (x : Coord) :
    (frozenCovectorMatrix g).mulVec x=fun i=>g x (axis i) := by
  funext i
  change (∑ j : Fin 4,g (axis j) (axis i)*x j)=_
  have Q := map_axis_expansion ((ContinuousLinearMap.apply ℝ ℝ (axis i)).comp g).toLinearMap x
  change (∑ j : Fin 4,x j*g (axis j) (axis i))=g x (axis i) at Q
  simpa only [mul_comm (a:=x _)] using Q

theorem frozenRaiseFlat_pair (g : EdgeMetric Coord) (hd : (frozenCovectorMatrix g).det≠0)
    (u w : Coord) : g (frozenRaiseFlat g u) w=flatPair u w := by
  let G := frozenCovectorMatrix g
  have E : G.mulVec (frozenRaiseFlat g u)=fun i=>flatPair u (axis i) := by
    change G.mulVec (G⁻¹.mulVec (fun i=>flatPair u (axis i)))=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]
  have e (i : Fin 4) : g (frozenRaiseFlat g u) (axis i)=flatPair u (axis i) :=
    congrFun ((frozenCovectorMatrix_mulVec g _).symm.trans E) i
  calc
    _ = ∑ i : Fin 4,w i*g (frozenRaiseFlat g u) (axis i) :=
      (map_axis_expansion (g (frozenRaiseFlat g u)).toLinearMap w).symm
    _ = ∑ i : Fin 4,w i*flatPair u (axis i) := by simp only [e]
    _ = _ := map_axis_expansion (flatPair u) w

def actualFrozenAffineMove (g : EdgeMetric Coord) (B : FlatDevelopedJet.LinearStrain)
    (c : Coord) : Coord→Coord :=
  fun x=>frozenRaiseFlat g (actualAffineVertexMove 0 B c x)

theorem actual_moved_frozen_edge_affine_derivative
    (g : EdgeMetric Coord) (hg : ∀ x y,g x y=g y x)
    (hd : (frozenCovectorMatrix g).det≠0) (B : FlatDevelopedJet.LinearStrain)
    (c : Coord) (hB : ∀ x u v,B x u v=B x v u) (S : AffineCell) (j k : Vtx) :
    HasDerivAt (fun t=>S.movedSquaredEdges (edgeMetricBilinForm g) (actualFrozenAffineMove g B c) t j k)
      (physicalMoment S (actualAffineStrain 0 B c) j k) 0 := by
  let ξ := actualFrozenAffineMove g B c
  let e := S.vertex k-S.vertex j
  let w := ξ (S.vertex k)-ξ (S.vertex j)
  have hpair : 2*g w e=physicalMoment S (actualAffineStrain 0 B c) j k := by
    have H := actual_affine_is_vertex_strain S 0 B c hB j k
    rw [H]
    change 2*g (ξ (S.vertex k)-ξ (S.vertex j)) e=_
    have A (A C : Coord→L[ℝ] ℝ) (u : Coord) : (A-C) u=A u-C u := rfl
    simp only [map_sub,A,ξ,actualFrozenAffineMove,frozenRaiseFlat_pair g hd,LinearMap.sub_apply,e]
    ring
  let f : ℝ→Coord := fun t=> e+t • w
  have hf : HasDerivAt f w 0 := by
    simpa only [f,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add e
  have F (t : ℝ) : S.movedSquaredEdges (edgeMetricBilinForm g) ξ t j k=g (f t) (f t) := by
    unfold AffineCell.movedSquaredEdges movedVertex
    rw [edgeMetricBilinForm_apply]
    have E : S.vertex k+t • ξ (S.vertex k)-(S.vertex j+t • ξ (S.vertex j))=f t := by
      dsimp [f,e,w]
      rw [smul_sub]
      abel
    rw [E]
  have hf0 : f 0=e := by simp [f]
  have H := ((hasDerivAt_const (0:ℝ) g).clm_apply hf).clm_apply hf
  have A (v w : Coord→L[ℝ] ℝ) (z : Coord) : (v+w) z=v z+w z := rfl
  have D : HasDerivAt (fun t=>g (f t) (f t)) (g w e+g e w) 0 := by
    simpa only [hf0,zero_apply,add_zero,zero_add,A] using H
  rw [hg e w,←two_mul,hpair] at D
  rw [show (fun t=>S.movedSquaredEdges (edgeMetricBilinForm g) (actualFrozenAffineMove g B c) t j k)=
    (fun t=>g (f t) (f t)) from funext F]
  exact D

omit [Fintype I] in
theorem normalizedMovedCircuitData_zero (X : I→PlaneIncidence P) (a : ℝ)
    (g : EdgeMetric Coord) (ξ : Coord→Coord) :
    normalizedMovedCircuitData X a g ξ 0=normalizedConstantMetricData X a g := by
  funext i
  unfold normalizedMovedCircuitData normalizedConstantMetricData
  change ((a^2)⁻¹ : ℝ) • (X i).after.movedSquaredEdges (edgeMetricBilinForm g) ξ 0=
    ((a^2)⁻¹ : ℝ) • (X i).after.constantSquaredEdge (edgeMetricBilinForm g)
  apply congrArg (((a^2)⁻¹ : ℝ) • ·)
  funext j k
  simp only [AffineCell.movedSquaredEdges,AffineCell.constantSquaredEdge,movedVertex,zero_smul,add_zero]

omit [Fintype I] in
theorem normalizedMovedCircuitData_hasActualAffineDerivative
    (X : I→PlaneIncidence P) (a : ℝ) (g : EdgeMetric Coord)
    (hg : ∀ u v,g u v=g v u) (hdet : (frozenCovectorMatrix g).det≠0)
    (B : FlatDevelopedJet.LinearStrain) (c : Coord) (hB : ∀ x u v,B x u v=B x v u) :
    HasDerivAt (normalizedMovedCircuitData X a g (actualFrozenAffineMove g B c))
      (normalizedPhysicalMomentDirection X a (actualAffineStrain 0 B c)) 0 := by
  refine hasDerivAt_pi.mpr fun i=>hasDerivAt_pi.mpr fun j=>hasDerivAt_pi.mpr fun k=>?_
  exact (actual_moved_frozen_edge_affine_derivative g hg hdet B c hB (X i).after j k).const_mul ((a^2)⁻¹)

theorem actualNormalizedLengthDefect_annihilates_affine_at_frozen
    (X : I→PlaneIncidence P) (next : Equiv.Perm I) (pos : I→Bool) (a : ℝ) (ha : a≠0)
    (g : EdgeMetric Coord) (hg : ∀ u v,g u v=g v u)
    (B : FlatDevelopedJet.LinearStrain) (c : Coord) (hB : ∀ x u v,B x u v=B x v u)
    (hdet : (frozenCovectorMatrix g).det≠0)
    (hGr : P.triangle.gram.det≠0)
    (same : ∀ i,(X i).after=(X (next i)).before)
    (signs : ∀ i, if pos i then 0<SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
      else SignedGramAngle.orientedArea (X i).ray (X (next i)).ray<0)
    (hT : tangentPairDet (edgeMetricBilinForm g)
      (P.triangle.tangent (refAxis 0)) (P.triangle.tangent (refAxis 1))≠0)
    (hCone : let G := edgeMetricBilinForm g
      P.constantSchur G ⟨1,0⟩ ⟨1,0⟩<0 ∧
      0<P.constantSchur G ⟨0,1⟩ ⟨0,1⟩ -
        (P.constantSchur G ⟨1,0⟩ ⟨0,1⟩)^2/P.constantSchur G ⟨1,0⟩ ⟨1,0⟩)
    (hSp : ∀ i,0<P.constantSchur (edgeMetricBilinForm g) (X i).ray (X i).ray)
    (hD : normalizedConstantMetricData X a g∈normalizedCircuitDomain X next a) :
    fderiv ℝ (actualNormalizedLengthDefect X next pos a) (normalizedConstantMetricData X a g)
      (normalizedPhysicalMomentDirection X a (actualAffineStrain 0 B c))=0 := by
  let L := normalizedMovedCircuitData X a g (actualFrozenAffineMove g B c)
  let D := actualNormalizedLengthDefect X next pos a
  let L₀ := normalizedConstantMetricData X a g
  let v := normalizedPhysicalMomentDirection X a (actualAffineStrain 0 B c)
  have L0 : L 0=L₀ := normalizedMovedCircuitData_zero X a g _
  have DI : HasFDerivAt D (fderiv ℝ D L₀) (L 0) := by
    rw [L0]
    exact (((actualNormalizedLengthDefect_contDiffOn X next pos a 1).contDiffAt
      ((isOpen_normalizedCircuitDomain X next a).mem_nhds hD)).differentiableAt (by norm_num)).hasFDerivAt
  have V : HasDerivAt L v 0 :=
    normalizedMovedCircuitData_hasActualAffineDerivative X a g hg hdet B c hB
  have HD : HasDerivAt (fun t=>D (L t)) (fderiv ℝ D L₀ v) 0 :=
    DI.comp_hasDerivAt 0 V
  have Z : (fun t=>D (L t))=ᶠ[𝓝 0] (fun _=>0) :=
    actual_frozen_moved_angles_zero_near X next pos a ha g hg _ hGr same signs hT hCone hSp
  exact HD.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq Z)

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

/-- The exact missing field of the §8 nonlinear Taylor comparison follows
from nondegeneracy and the physical uniformly admissible frozen branch. -/
theorem PhysicalGeodesicHistory.taylorCircuit_affine_zero_at_actual_frozen
    (G : PhysicalGeodesicHistory R) (n : ℕ) (h : H n) (t : ℝ) (c : Coord)
    (hDiff : DifferentiableAt ℝ (fun x=>G.g (t,x)) c)
    (hdet : (frozenCovectorMatrix (G.g (t,c))).det≠0)
    (B : PhysicalFrozenTaylorAdmissible G n h t c) :
    fderiv ℝ (G.taylorCircuit n h) (G.taylorFrozenLengths n h t c) (G.taylorAffineTerm n h t c)=0 := by
  rw [G.taylorFrozenLengths_eq_constant n h t c]
  let D := R.registry n
  let X := D.indexedIncidence h
  let next := finRotate (D.walk h).length
  let a := D.localHingeScale h
  let g := G.g (t,c)
  let p := fderiv ℝ (fun x=>G.g (t,x)) c
  have H (x u v : Coord) : p x u v=p x v u :=
    FlatDevelopedJet.metric_fderiv_symmetric _ c hDiff (fun x=>G.metric_symm (t,x)) x u v
  have A : G.taylorAffineTerm n h t c=normalizedPhysicalMomentDirection X a (actualAffineStrain 0 p c) := by
    unfold PhysicalGeodesicHistory.taylorAffineTerm
    congr 1
    funext x
    exact (zero_add (p (x-c))).symm
  rw [A]
  exact actualNormalizedLengthDefect_annihilates_affine_at_frozen X next (G.pos n h) a
    (D.localHingeScale_pos h).ne' g (G.metric_symm (t,c)) p c H hdet
    (D.anchorTriangle_gram_pos h).ne' (D.indexedIncidence_matches h) (G.orientation_registered n h)
    B.tangent_det B.rest_cone B.ray_spacelike (G.taylorFrozenLengths_eq_constant n h t c ▸ B.length_domain)

#print axioms frozenRaiseFlat_pair
#print axioms actual_moved_frozen_edge_affine_derivative
#print axioms actualNormalizedLengthDefect_annihilates_affine_at_frozen
#print axioms PhysicalGeodesicHistory.taylorCircuit_affine_zero_at_actual_frozen
end
end SAQG.Sections.Gravity.ReggeInterpolation
