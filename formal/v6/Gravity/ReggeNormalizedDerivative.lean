import Gravity.ReggeStrictLengthCircuit

/-! On the actual normalized length branch, the ordinary Fréchet
derivative applied to the ten physical line moments is the signed
developed boost defect. In particular it annihilates genuine affine
vertex strain, not an abstract presumed defect kernel. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 850000

variable {I : Type} [Fintype I] {P : PhysicalNormalPlane}

def normalizedPhysicalMomentDirection (X : I→PlaneIncidence P)
    (a : ℝ) (p : Coord→EdgeMetric Coord) : I→EdgeData :=
  fun i j k => (a^2)⁻¹ * physicalMoment (X i).after p j k

theorem actualNormalizedLengthDefect_fderiv_moments
    (X : I→PlaneIncidence P) (next : Equiv.Perm I) (pos : I→Bool)
    (a : ℝ) (ha : a≠0) (p : Coord→EdgeMetric Coord)
    (sameCell : ∀ i,(X i).after=(X (next i)).before)
    (strict : ∀ i, if pos i then 0<SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
      else SignedGramAngle.orientedArea (X i).ray (X (next i)).ray<0)
    (hn : let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1);
      flatPair x x*flatPair y y-(flatPair x y)^2≠0) :
    fderiv ℝ (actualNormalizedLengthDefect X next pos a)
        (flatNormalizedCircuitData X a) (normalizedPhysicalMomentDirection X a p)=
      -(∑ i : I,(X i).transition p) := by
  let base := flatNormalizedCircuitData X a
  let v := normalizedPhysicalMomentDirection X a p
  let D := actualNormalizedLengthDefect X next pos a
  have ho (i : I) : SignedGramAngle.orientedArea (X i).ray (X (next i)).ray≠0 := by
    have hs := strict i
    cases he : pos i
    · exact (show SignedGramAngle.orientedArea (X i).ray (X (next i)).ray<0 from
        by simpa [he] using hs).ne
    · exact (show 0<SignedGramAngle.orientedArea (X i).ray (X (next i)).ray from
        by simpa [he] using hs).ne'
  have hbase := actualNormalizedLengthDefect_flatStrict X next a ha hn ho
  have hD : DifferentiableAt ℝ D base :=
    ((actualNormalizedLengthDefect_contDiffOn X next pos a 1).contDiffAt
      ((isOpen_normalizedCircuitDomain X next a).mem_nhds hbase)).differentiableAt (by norm_num)
  have hlin : HasDerivAt (fun t : ℝ => base+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add base
  have hfirst : HasDerivAt (fun t : ℝ => D (base+t • v)) ((fderiv ℝ D base) v) 0 := by
    have hD₀ : HasFDerivAt D (fderiv ℝ D base) (base+(0:ℝ) • v) := by
      simpa only [zero_smul,add_zero] using hD.hasFDerivAt
    exact hD₀.comp_hasDerivAt (0:ℝ) hlin
  let L := fun (S : AffineCell) (t : ℝ) (j k : Vtx) =>
    S.flatSquaredEdge j k+t*physicalMoment S p j k
  have hL₀ (i : I) : L (X i).after 0=(X i).after.flatSquaredEdge := by
    funext j k
    simp [L]
  have hL (i : I) (j k : Vtx) :
      HasDerivAt (fun t => L (X i).after t j k) (physicalMoment (X i).after p j k) 0 := by
    simpa [L] using ((hasDerivAt_id (0:ℝ)).mul_const
      (physicalMoment (X i).after p j k)).const_add ((X i).after.flatSquaredEdge j k)
  have hsecond := indexed_actual_length_wedges_first_deriv X next p L sameCell hL₀ hL pos strict hn
  have hData (t : ℝ) (i : I) : a^2 • (base+t • v) i=L (X i).after t := by
    ext j k
    change a^2*((a^2)⁻¹*((X i).after.flatSquaredEdge j k)+
      t*((a^2)⁻¹*physicalMoment (X i).after p j k)) =
      (X i).after.flatSquaredEdge j k+t*physicalMoment (X i).after p j k
    field_simp [ha]
  have eqF : (fun t : ℝ => D (base+t • v)) =
      fun t => ∑ i : I,P.actualEdgeWedge (X i).after (L (X i).after t) (pos i)
        (X i).ray (X (next i)).ray := by
    funext t
    unfold D actualNormalizedLengthDefect
    simp only [hData]
  rw [eqF] at hfirst
  exact hfirst.unique hsecond

theorem indexed_transition_zero_of_vertex_strain (X : I→PlaneIncidence P) (next : Equiv.Perm I)
    (p : Coord→EdgeMetric Coord) (ξ : Coord→Coord)
    (sameCell : ∀ i,(X i).after=(X (next i)).before) (strain : ∀ S,VertexEdgeStrain S p ξ) :
    (∑ i : I,(X i).transition p)=0 := by
  let g := fun S : AffineCell => (P.jacobian2 (S.vertexJacobian ξ)).gauge
  have hg (i : I) : (X i).transition p=g (X i).before-g (X i).after := by
    have h := (X i).vertexStrain_gauged_transition_zero p ξ (strain _) (strain _)
    change (X i).transition p+g (X i).after-g (X i).before=0 at h
    linarith
  have hsum : (∑ i : I,g (X i).after)=∑ i : I,g (X i).before := by
    calc
      _ = ∑ i : I,g (X (next i)).before := by
        apply Finset.sum_congr rfl
        intro i _
        rw [sameCell i]
      _ = _ := Equiv.sum_comp next (fun i => g (X i).before)
  simp only [hg,Finset.sum_sub_distrib,hsum,sub_self]

theorem actualNormalizedLengthDefect_annihilates_affine_at_eta
    (X : I→PlaneIncidence P) (next : Equiv.Perm I) (pos : I→Bool)
    (a : ℝ) (ha : a≠0) (K : EdgeMetric Coord) (B : FlatDevelopedJet.LinearStrain) (c : Coord)
    (hB : ∀ x u v,B x u v=B x v u)
    (sameCell : ∀ i,(X i).after=(X (next i)).before)
    (strict : ∀ i, if pos i then 0<SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
      else SignedGramAngle.orientedArea (X i).ray (X (next i)).ray<0)
    (hn : let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1);
      flatPair x x*flatPair y y-(flatPair x y)^2≠0) :
    fderiv ℝ (actualNormalizedLengthDefect X next pos a)
        (flatNormalizedCircuitData X a)
        (normalizedPhysicalMomentDirection X a (actualAffineStrain K B c))=0 := by
  rw [actualNormalizedLengthDefect_fderiv_moments X next pos a ha _ sameCell strict hn]
  rw [indexed_transition_zero_of_vertex_strain X next _
    (actualAffineVertexMove K B c) sameCell (fun S => actual_affine_is_vertex_strain S K B c hB)]
  simp

end
end SAQG.Sections.Gravity.ReggeInterpolation
