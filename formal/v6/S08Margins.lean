import S08Branch

/-! §8.5. Read the compact shape controls from the registered facet
margins. The head incidence has the same three sides as the measured
triangle. In particular its positive determinant has the *same* lower
bound as the tangent determinant used by the angular calculation. -/
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 750

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

def nativeFlatEdge (p : NativeEdgeMark) : ℝ := flatPairContinuous p.2.2 p.2.2

def nativeFlatLengths (q : NativeWedgeMark) : EdgeData := fun j k => nativeFlatEdge (q.1 j k)
def nativeFlatTriple (q : NativeAreaMark) : Fin 3 → ℝ := fun j => nativeFlatEdge (q j)

theorem native_flat_lengths_eq (z : ∀ n,H n→Ref 2) (n : ℕ) (h : H n)
    (i : Fin ((R.registry n).walk h).length) :
    let D := R.registry n
    nativeFlatLengths (nativeWedgeMark R z n h i)=
      flatNormalizedCircuitData (D.indexedIncidence h) (D.localHingeScale h) i := by
  intro D
  let a := D.localHingeScale h
  let S := (R.cell n (R.incidentCell n h i)).S
  have e : S=(D.indexedIncidence h i).after := R.incidentCell_matches n h i
  funext j k
  change flatPairContinuous (normalizedHingeEdgeVector S a j k) (normalizedHingeEdgeVector S a j k)=
    (a^2)⁻¹ * (D.indexedIncidence h i).after.flatSquaredEdge j k
  rw [←e,normalizedHingeEdgeVector,map_smul flatPairContinuous]
  have E : ∀ (A : Coord→L[ℝ]ℝ) (v : Coord),(a⁻¹ • A) v=a⁻¹*A v := fun _ _=>rfl
  rw [E,map_smul,smul_eq_mul,←mul_assoc,←mul_inv,←pow_two]
  rfl

theorem native_flat_area_eq (z : ∀ n,H n→Ref 2) (n : ℕ) (h : H n) :
    let D := R.registry n
    let P := physicalAnchor D.A (D.ref h)
    gramDet (nativeFlatTriple (nativeAreaMark R z n h))=P.triangle.gram.det/(D.localHingeScale h)^4 := by
  intro D P
  let i := D.headIndex h
  let X := D.indexedIncidence h i
  let a := D.localHingeScale h
  let v := nativeFlatTriple (nativeAreaMark R z n h)
  have ha : a≠0 := (D.localHingeScale_pos h).ne'
  have edge (j k : Option (Fin 2)) :
      a^2*nativeFlatLengths (nativeWedgeMark R z n h i) (X.afterHingeVertex j) (X.afterHingeVertex k)=
      flatPair (P.triangle.vertex k-P.triangle.vertex j) (P.triangle.vertex k-P.triangle.vertex j) := by
    rw [native_flat_lengths_eq]
    change a^2*((a^2)⁻¹*X.after.flatSquaredEdge (X.afterHingeVertex j) (X.afterHingeVertex k))=_
    rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ha),one_mul,AffineCell.flatSquaredEdge,
      X.afterHingeVertex_physical,X.afterHingeVertex_physical]
  have eq : P.triangle.squaredSides=fun j=>a^2*v j := by
    funext j
    fin_cases j
    · exact (edge none (some 0)).symm
    · exact (edge none (some 1)).symm
    · exact (edge (some 0) (some 1)).symm
  have H := P.triangle.squaredSides_gram
  rw [eq] at H
  have Z : gramDet (fun j=>a^2*v j)=a^4*gramDet v := by unfold gramDet; ring
  exact (eq_div_iff (pow_ne_zero _ ha)).mpr (by rw [mul_comm,←Z]; exact H)

theorem native_flat_shape_bounds (G : PhysicalGeodesicHistory R)
    (z : ∀ n,H n→Ref 2) (C : ℝ) (hC : 0<C) (S : UniformCausalShape R)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C) :
    ∃ Cg μ L : ℝ, 0<μ ∧ 0≤L ∧
      (∀ n h i, let q := nativeWedgeMark R z n h i
        ‖q.2‖≤L ∧ q.2 (nativeFlatLengths q)∈compactWedgeClass Cg μ) ∧
      (∀ n h, μ≤gramDet (nativeFlatTriple (nativeAreaMark R z n h))) := by
  obtain ⟨Cg,μ,A,hμ,hA,prim,coef⟩ := S.uniform_flat_primitive_wedges G C hC shape
  refine ⟨Cg,μ,24*A^2,hμ,by positivity,?_,?_⟩
  · intro n h i q
    let D := R.registry n
    let X := D.indexedIncidence h
    let a := D.localHingeScale h
    let P := physicalAnchor D.A (D.ref h)
    let w := normalizedWedgeFrame P a (X i).ray (X (finRotate _ i)).ray
    refine ⟨normalizedPhysicalGram_norm (X i).after a A w hA (coef n h i),?_⟩
    unfold q
    rw [native_flat_lengths_eq]
    exact prim n h i
  · intro n h
    let D := R.registry n
    let P := physicalAnchor D.A (D.ref h)
    let i := D.headIndex h
    let X := D.indexedIncidence h
    let a := D.localHingeScale h
    have h0 : 0<a := D.localHingeScale_pos h
    have V := (prim n h i).2.1
    change μ≤|wedgeTangentDet (P.flatNormalizedWedgeGram (X i).after a
      (X i).ray (X (finRotate _ i)).ray)| at V
    rw [P.flatNormalizedWedgeGram_tangent_det _ _ h0.ne' (X i).after_size,
      abs_of_pos (div_pos (D.anchorTriangle_gram_pos h) (pow_pos h0 4))] at V
    rw [native_flat_area_eq]
    exact V

theorem native_wedge_direction_box (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (n : ℕ) (h : H n) (i : Fin ((R.registry n).walk h).length) (j k : Vtx) :
    let p := (nativeWedgeMark R z n h i).1 j k
    ‖p.2.1‖≤1 ∧ ‖p.2.2‖≤1 := by
  let D := R.registry n
  let S := (R.cell n (R.incidentCell n h i)).S
  have E : S=(D.indexedIncidence h i).after := R.incidentCell_matches n h i
  have hh : S.h≤D.localHingeScale h := by rw [E]; exact D.indexedAfter_size_le_hingeScale h i
  have hr : R.hingeSample z n h∈convexHull ℝ (range S.vertex) := by
    rw [E,←(D.indexedIncidence h i).after.physicalSimplex_eq_registeredHull]
    exact (D.indexedIncidence h i).triangle_in_after_simplex (z n h) (hz n h)
  exact actual_normalized_incidence_control_bounds S _ (D.localHingeScale_pos h) hh _ hr j k

#print axioms native_flat_lengths_eq
#print axioms native_flat_area_eq
#print axioms native_flat_shape_bounds
#print axioms native_wedge_direction_box
end
end SAQG.Sections.Gravity.ReggeInterpolation
