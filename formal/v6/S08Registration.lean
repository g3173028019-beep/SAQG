import S08Area
import S08Scale
import Gravity.Section08PrimitiveChartActualEdge
import Gravity.ReggeAdaptiveHingeGeometry

/-! §8.5. The chart parameters below are computed from the actual mesh.
The three sides are selected from the head of the *same* developed circuit.
No regularity of the stored edge representatives enters this construction. -/
open Filter Set MeasureTheory
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 750

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

abbrev NativeEdgeMark := CommonPhysicalControl Coord
abbrev NativeWedgeMark := CommonWedgeControls NativeEdgeMark
abbrev NativeAreaMark := Fin 3 → NativeEdgeMark

def nativeWedgeMark (R : PhysicalFiniteRefinement Q T E H) (z : ∀ n,H n→Ref 2)
    (n : ℕ) (h : H n) (i : Fin ((R.registry n).walk h).length) : NativeWedgeMark :=
  let D := R.registry n
  let X := D.indexedIncidence h
  let a := D.localHingeScale h
  let S := (R.cell n (R.incidentCell n h i)).S
  let c := R.hingeSample z n h
  (fun j k => (c,normalizedHingeOriginOffset S a c j,normalizedHingeEdgeVector S a j k),
   normalizedPhysicalGram (X i).after a
    (normalizedWedgeFrame (physicalAnchor D.A (D.ref h)) a (X i).ray (X (finRotate _ i)).ray))

def nativeAreaMark (R : PhysicalFiniteRefinement Q T E H) (z : ∀ n,H n→Ref 2)
    (n : ℕ) (h : H n) : NativeAreaMark :=
  let D := R.registry n
  let X := D.indexedIncidence h (D.headIndex h)
  let m := nativeWedgeMark R z n h (D.headIndex h)
  let e := fun i j => m.1 (X.afterHingeVertex i) (X.afterHingeVertex j)
  ![e none (some 0),e none (some 1),e (some 0) (some 1)]

theorem native_chart_circuit
    (G : PhysicalGeodesicHistory R) (g1 : ContDiff ℝ 1 G.g)
    (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (T₀ C : ℝ) (W : ActualCommonPrimitiveChart G.Γ G.g T₀ C 1 1)
    (anchor : ∀ n h,‖R.hingeSample z n h‖≤C)
    (n : ℕ) (h : H n) (haδ : (R.registry n).localHingeScale h≤W.δ)
    (t : ℝ) (ht : |t|≤T₀) :
    let a := (R.registry n).localHingeScale h
    let c := R.hingeSample z n h
    let L := commonHingeCircuit W.U G (nativeWedgeMark R z) n h
    L a t=G.taylorActualLengths n h t ∧
    L 0 t=G.taylorFrozenLengths n h t c ∧
    HasDerivAt (fun s => L s t) (a⁻¹ • G.taylorAffineTerm n h t c) 0 := by
  intro a c L
  let D := R.registry n
  let q := R.incidentCell n h
  let S := fun i => (R.cell n (q i)).S
  have eS (i) : S i=(D.indexedIncidence h i).after := R.incidentCell_matches n h i
  have ha : 0<a := D.localHingeScale_pos h
  have hh (i) : (S i).h≤a := by rw [eS]; exact D.indexedAfter_size_le_hingeScale h i
  have hr (i) : c∈convexHull ℝ (range (S i).vertex) := by
    rw [eS,←(D.indexedIncidence h i).after.physicalSimplex_eq_registeredHull]
    exact (D.indexedIncidence h i).triangle_in_after_simplex (z n h) (hz n h)
  have edge (i) (j k : Vtx) :=
    original_primitive_chart_geodesic_actual_edge G T₀ C W n (q i) j k c a t ha haδ ht
      (anchor n h) (hh i) (hr i) g1
  refine ⟨?_,?_,?_⟩
  · funext i j k
    exact (edge i j k).1
  · funext i j k
    let d := normalizedHingeEdgeVector (S i) a j k
    refine (edge i j k).2.1.trans ?_
    change G.g (t,c) d d=(a^2)⁻¹*G.g (t,c)
      ((D.indexedIncidence h i).after.vertex k-(D.indexedIncidence h i).after.vertex j)
      ((D.indexedIncidence h i).after.vertex k-(D.indexedIncidence h i).after.vertex j)
    unfold d normalizedHingeEdgeVector
    rw [eS,map_smul (G.g (t,c))]
    have E : ∀ (A : Coord→L[ℝ]ℝ) (v : Coord),(a⁻¹ • A) v=a⁻¹*A v := fun _ _=>rfl
    rw [E,map_smul,smul_eq_mul,←mul_assoc,←mul_inv,←pow_two]
  · apply hasDerivAt_pi.2
    intro i
    apply hasDerivAt_pi.2
    intro j
    apply hasDerivAt_pi.2
    intro k
    let F := fun x => fderiv ℝ (fun y => G.g (t,y)) c (x-c)
    change HasDerivAt (fun s => L s t i j k)
      (a⁻¹*((a^2)⁻¹*physicalMoment (D.indexedIncidence h i).after F j k)) 0
    rw [←eS]
    exact (edge i j k).2.2

theorem native_area_readback (G : PhysicalGeodesicHistory R)
    (z : ∀ n,H n→Ref 2) (U : UniformChart (ℝ×(NativeEdgeMark×ℝ)) Coord)
    (n : ℕ) (h : H n) (t : ℝ)
    (circuit : commonHingeCircuit U G (nativeWedgeMark R z) n h
      ((R.registry n).localHingeScale h) t=G.taylorActualLengths n h t) :
    G.hingeNormalizedSides n h t =
      physicalTriple U (((R.registry n).localHingeScale h,nativeAreaMark R z n h),t) := by
  let D := R.registry n
  let X := D.indexedIncidence h (D.headIndex h)
  have read (i j : Option (Fin 2)) := congrArg
    (fun M : HingeCircuitData R n h => M (D.headIndex h) (X.afterHingeVertex i) (X.afterHingeVertex j))
    circuit
  funext i
  fin_cases i
  · exact (read none (some 0)).symm
  · exact (read none (some 1)).symm
  · exact (read (some 0) (some 1)).symm

#print axioms native_chart_circuit
#print axioms native_area_readback
end
end SAQG.Sections.Gravity.ReggeInterpolation
