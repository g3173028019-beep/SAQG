import Gravity.ReggeLiteralFaceGramMargin
import Gravity.ReggeMovedSharedHinge
import Gravity.ReggeRegisteredMaxHingeOwner

/-! The actual conormal facet and its actual hinge Gram determinants get
bounds at the max incident physical scale from the literal mesh
condition. Vertex correspondence and local scale comparison both refer
to the same registered mesh, not an independently chosen chart. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000

theorem AdjacentSpacelikeFacet.lower_chart_actual_vertex
    (A : AdjacentSpacelikeFacet) (i : TriangleLabel) (j : Option (Fin 3)) :
    (∃ k, (A.lowerChart i).toProperParam.vertex j=A.future.vertex k) ∧
    (∃ k, (A.lowerChart i).toProperParam.vertex j=A.past.vertex k) := by
  cases i with
  | some k => exact ⟨⟨A.futureVertex j,A.future_geometry j⟩,⟨A.pastVertex j,A.past_geometry j⟩⟩
  | none =>
    let l := (capSwap 0).symm j
    have h : (A.lowerChart none).toProperParam.vertex j=A.facet.embed (simplexRefVertex l) := by
      change (A.facet.relabel (capSwap 0)).embed (simplexRefVertex j)=_
      rw [A.facet.relabel_embed,rebase_reference_vertex]
    exact ⟨⟨A.futureVertex l,h.trans (A.future_geometry l)⟩,⟨A.pastVertex l,h.trans (A.past_geometry l)⟩⟩

theorem SpacelikeAffineFacet.lower_proper_gram_eq (F : SpacelikeAffineFacet) (k : Fin 3) :
    (F.lowerProperParam k).gram=F.lowerGram k := by
  ext i j
  rw [ProperParam.gram_apply]
  change lorentz (F.tangent (k.insertNth 0 (refAxis i))) (F.tangent (k.insertNth 0 (refAxis j)))=_
  rw [insertZero_refAxis,insertZero_refAxis]
  rfl

theorem SpacelikeAffineFacet.toProperParam_gram_eq (F : SpacelikeAffineFacet) :
    F.toProperParam.gram=F.gram := by
  ext i j
  rw [ProperParam.gram_apply]
  rfl

theorem ProperParam.spoke_norm_le_cell_size {d : ℕ} (P : ProperParam d) (S : AffineCell)
    (vertices : ∀ j,∃ k,P.vertex j=S.vertex k) (i : Fin d) :
    ‖P.tangent (refAxis i)‖≤S.h := by
  obtain ⟨j,hj⟩ := vertices none
  obtain ⟨k,hk⟩ := vertices (some i)
  rw [←P.vertex_spoke i,hj,hk]
  exact S.side_length_le j k

def normalizedGramBudget (d : ℕ) (m : ℝ) : ℝ := (d.factorial:ℝ)*((d:ℝ)/m)^d

structure ActualNormalizedLowerFaceMargins (F : SpacelikeAffineFacet) (k : Fin 3)
    (a m : ℝ) : Prop where
  normalized_coercive : ∀ u : Ref 3,m*a^2*‖u‖^2≤lorentz (F.tangent u) (F.tangent u)
  normalized_spokes : ∀ i : Fin 3,‖F.tangent (refAxis i)‖≤a
  facet_lower : 1≤normalizedGramBudget 3 m*(F.gram.det/a^6)
  facet_upper : F.gram.det/a^6≤6*‖flatPairContinuous‖^3
  hinge_lower : 1≤normalizedGramBudget 2 m*((F.lowerGram k).det/a^4)
  hinge_upper : (F.lowerGram k).det/a^4≤2*‖flatPairContinuous‖^2

theorem SpacelikeAffineFacet.actual_normalized_lower_face_margins
    (F : SpacelikeAffineFacet) (k : Fin 3) (a m : ℝ) (ha : 0<a) (hm : 0<m)
    (coercive : ∀ u : Ref 3,m*a^2*‖u‖^2≤lorentz (F.tangent u) (F.tangent u))
    (spokes : ∀ i : Fin 3,‖F.tangent (refAxis i)‖≤a) :
    ActualNormalizedLowerFaceMargins F k a m := by
  have hf := F.toProperParam.normalized_gram_bounds_from_actual_spokes a m ha hm
    (by rw [F.toProperParam_gram_eq]; exact F.gramDetPos) coercive spokes
  have hc (u : Ref 2) : m*a^2*‖u‖^2≤lorentz ((F.lowerProperParam k).tangent u) ((F.lowerProperParam k).tangent u) := by
    change _≤lorentz (F.tangent (k.insertNth 0 u)) (F.tangent (k.insertNth 0 u))
    simpa only [norm_facet_insert_zero] using coercive (k.insertNth 0 u)
  have hs (i : Fin 2) : ‖(F.lowerProperParam k).tangent (refAxis i)‖≤a := by
    change ‖F.tangent (k.insertNth 0 (refAxis i))‖≤_
    rw [insertZero_refAxis]
    exact spokes _
  have hh := (F.lowerProperParam k).normalized_gram_bounds_from_actual_spokes a m ha hm
    (by rw [F.lower_proper_gram_eq]; exact F.lowerGram_pos k) hc hs
  rw [F.toProperParam_gram_eq] at hf
  rw [F.lower_proper_gram_eq] at hh
  exact ⟨coercive,spokes,by simpa [normalizedGramBudget] using hf.1,by norm_num at hf; exact hf.2,
    by simpa [normalizedGramBudget] using hh.1,by norm_num at hh; exact hh.2⟩

theorem TrueInteriorFace.actual_lower_margins_from_literal_cell {U V : SpacelikeCell4}
    {u v : Vtx} {A : AdjacentSpacelikeFacet} (I : TrueInteriorFace U V u v A)
    (b : Bool) (i : TriangleLabel) (a C μ : ℝ) (ha : 0<a) (hC : 0<C) (hμ : 0<μ)
    (small : (if b then U.S.h else V.S.h)≤a)
    (large : a≤C*(if b then U.S.h else V.S.h))
    (literal : ∀ w : Ref 3,μ*(if b then U.S.h else V.S.h)^2*‖w‖^2≤
      lorentz ((if b then (U.S.boundaryProperParam u).tangent else (V.S.boundaryProperParam v).tangent) w)
        ((if b then (U.S.boundaryProperParam u).tangent else (V.S.boundaryProperParam v).tangent) w)) :
    ActualNormalizedLowerFaceMargins (A.lowerChart i) (lowerLabel i) a (μ/(81*C^2)) := by
  let S := if b then U.S else V.S
  have hab : a≤C*S.h := by cases b <;> simpa [S] using large
  have hsmall : S.h≤a := by cases b <;> simpa [S] using small
  have hshape : ∀ w : Ref 3,(μ*S.h^2/9)*‖w‖^2≤lorentz (A.facet.tangent w) (A.facet.tangent w) := by
    cases b
    · exact I.past_facet_literal_coercivity _ (by dsimp [S]; positivity) (by simpa [S] using literal)
    · exact I.future_facet_literal_coercivity _ (by dsimp [S]; positivity) (by simpa [S] using literal)
  have hr : (μ/(81*C^2))*a^2≤(μ*S.h^2/9)/9 := by
    calc
      _≤(μ/(81*C^2))*(C*S.h)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab _) (by positivity)
      _=_ := by field_simp [hC.ne']; ring
  have hc (w : Ref 3) : (μ/(81*C^2))*a^2*‖w‖^2≤
      lorentz ((A.lowerChart i).tangent w) ((A.lowerChart i).tangent w) :=
    (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans
      (A.lower_chart_literal_coercivity i _ (by positivity) hshape w)
  have hv (j : Option (Fin 3)) : ∃ k,(A.lowerChart i).toProperParam.vertex j=S.vertex k := by
    cases b
    · rcases (A.lower_chart_actual_vertex i j).2 with ⟨k,hk⟩
      exact ⟨k,hk.trans (congrArg (fun P : AffineCell => P.vertex k) I.past_cell).symm⟩
    · rcases (A.lower_chart_actual_vertex i j).1 with ⟨k,hk⟩
      exact ⟨k,hk.trans (congrArg (fun P : AffineCell => P.vertex k) I.future_cell).symm⟩
  have hsp (j : Fin 3) : ‖(A.lowerChart i).tangent (refAxis j)‖≤a :=
    ((A.lowerChart i).toProperParam.spoke_norm_le_cell_size S hv j).trans hsmall
  exact (A.lowerChart i).actual_normalized_lower_face_margins (lowerLabel i) a _ ha
    (by positivity) hc hsp

#print axioms AdjacentSpacelikeFacet.lower_chart_actual_vertex
#print axioms SpacelikeAffineFacet.lower_proper_gram_eq
#print axioms SpacelikeAffineFacet.toProperParam_gram_eq
#print axioms ProperParam.spoke_norm_le_cell_size
#print axioms SpacelikeAffineFacet.actual_normalized_lower_face_margins
#print axioms TrueInteriorFace.actual_lower_margins_from_literal_cell
end
end SAQG.Sections.Gravity.ReggeInterpolation
