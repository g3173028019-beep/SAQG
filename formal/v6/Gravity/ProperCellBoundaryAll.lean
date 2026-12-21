import Gravity.ProperCellBoundaryFlux

/-! The proper four-dimensional Stokes formula counts each actual
tetrahedral facet once: four lower slices and the single cap. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 850000

def cellCapVertexIndex (k : Fin 4) : FacetLabel ≃ Fin 4 where
  toFun u := u.elim k k.succAbove
  invFun j := Fin.succAboveCases k none some j
  left_inv u := by fin_cases k <;> fin_cases u <;> decide
  right_inv j := by fin_cases k <;> fin_cases j <;> decide

theorem AffineCell.capProper_vertex (S : AffineCell) (k : Fin 4) (u : FacetLabel) :
    (S.capProperParam k).vertex u=S.chartMap (refAxis (cellCapVertexIndex k u)) := by
  unfold ProperParam.vertex
  rw [S.capProperParam_embed]
  have he : k.insertNth (height (simplexRefVertex u)) (simplexRefVertex u)
      =refAxis (cellCapVertexIndex k u) := by
    cases u with
    | none =>
      change k.insertNth (height (0:Ref 3)) 0=refAxis k
      have hz : height (0:Ref 3)=1 := by simp [height]
      rw [hz]
      funext i
      exact Fin.succAboveCases k (by simp [refAxis]) (fun j => by
        simp [refAxis,(Fin.succAbove_ne k j).symm]) i
    | some j =>
      change k.insertNth (height (refAxis j)) (refAxis j)=refAxis (k.succAbove j)
      have hz : height (refAxis j)=0 := by simp [height,refAxis]
      rw [hz]
      exact insertZeroCLM_axis k j
  rw [he]

theorem AffineCell.cap_projected_integral (S : AffineCell) (k l : Fin 4) (f : Coord → ℝ) :
    (∫ y in solid 3, f (S.chartMap (k.insertNth (height y) y)))=
    (∫ y in solid 3, f (S.chartMap (l.insertNth (height y) y))) := by
  let P := S.capProperParam k
  let Q := S.capProperParam l
  let σ : Equiv.Perm FacetLabel := (cellCapVertexIndex l).trans (cellCapVertexIndex k).symm
  have hv (u : FacetLabel) : Q.vertex u=P.vertex (σ u) := by
    change (S.capProperParam l).vertex u=(S.capProperParam k).vertex (σ u)
    rw [S.capProper_vertex,S.capProper_vertex]
    simp [σ]
  have he := P.same_vertices_rebased Q σ hv
  have h := rebase_integral_invariant σ (f ∘ Q.embed)
  simp_rw [Function.comp_apply,←Q.embed_rebased,he,P,Q,S.capProperParam_embed] at h
  exact h

def AffineCell.boundaryProperParam (S : AffineCell) : Vtx → ProperParam 3
  | none => S.capProperParam 0
  | some k => S.lowerProperParam k

def AffineCell.boundaryOutward (S : AffineCell) : Vtx → Coord
  | none => (S.rebaseCell (lowerCapSwap 3 0)).outwardLorentzLower 0
  | some k => S.outwardLorentzLower k

/-- Independent of an eventual matching neighboring cell. Strict
positivity of each face Gram is a geometric admissibility hypothesis. -/
theorem AffineCell.faceTestFlux_proper (S : AffineCell) (h : 0<S.h)
    (hK : ∀ k, 0<(S.lowerFaceGram k).det)
    (hcap : 0<((S.rebaseCell (lowerCapSwap 3 0)).lowerFaceGram 0).det)
    (v : Coord) (f : Coord → ℝ) (hf : Continuous f) :
    invariantVolumeFactor*S.faceTestFlux v f =
      ∑ j : Vtx, (-flatPair v (S.boundaryOutward j))*
        (∫ x, f x ∂(S.boundaryProperParam j).measure) := by
  rw [Fintype.sum_option]
  have hl (k : Fin 4) := S.lower_proper_flux k h (hK k) v f hf.measurable
  have hc := S.cap_proper_flux 0 h hcap v f hf.measurable
  change _=(-flatPair v ((S.rebaseCell (lowerCapSwap 3 0)).outwardLorentzLower 0))*
      (∫ x, f x ∂(S.capProperParam 0).measure) +
      ∑ k : Fin 4, (-flatPair v (S.outwardLorentzLower k))*
        (∫ x, f x ∂(S.lowerProperParam k).measure)
  simp_rw [←hl,←hc]
  unfold AffineCell.faceTestFlux AffineCell.lowerBoundaryTerm
  have hi (k : Fin 4) :
      (∫ y in solid 3,
        f (S.chartMap (k.insertNth (height y) y))-f (S.chartMap (k.insertNth 0 y)))=
      (∫ y in solid 3, f (S.chartMap (k.insertNth (height y) y))) -
        (∫ y in solid 3, f (S.chartMap (k.insertNth 0 y))) := by
    have hA : Continuous (fun y => f (S.chartMap (k.insertNth (height y) y))) := by
      simp_rw [←S.capProperParam_embed]
      exact hf.comp (S.capProperParam k).embed_continuous
    have hB : Continuous (fun y => f (S.chartMap (k.insertNth 0 y))) := by
      change Continuous (fun y => f (S.lowerParam k y))
      simp_rw [←S.lowerProperParam_embed]
      exact hf.comp (S.lowerProperParam k).embed_continuous
    exact integral_sub (hA.continuousOn.integrableOn_compact (solid_compact 3))
      (hB.continuousOn.integrableOn_compact (solid_compact 3))
  simp_rw [hi,S.cap_projected_integral _ 0 f]
  rw [Finset.mul_sum]
  let I := ∫ y in solid 3, f (S.chartMap ((0:Fin 4).insertNth (height y) y))
  let J := fun k : Fin 4 => ∫ y in solid 3, f (S.chartMap (k.insertNth 0 y))
  change (∑ k : Fin 4, invariantVolumeFactor*(S.directionCoeffs v k*S.jacobian*(I-J k)))=
    invariantVolumeFactor*S.jacobian*(∑ j,S.directionCoeffs v j)*I+
      ∑ k : Fin 4,invariantVolumeFactor*(-(S.jacobian*S.directionCoeffs v k)*J k)
  have hterm (k : Fin 4) :
      invariantVolumeFactor*(S.directionCoeffs v k*S.jacobian*(I-J k))=
      (invariantVolumeFactor*S.jacobian*I)*S.directionCoeffs v k+
        invariantVolumeFactor*(-(S.jacobian*S.directionCoeffs v k)*J k) := by ring
  simp_rw [hterm,Finset.sum_add_distrib,←Finset.mul_sum]
  congr 1
  ring

end
end SAQG.Sections.Gravity.ReggeInterpolation
