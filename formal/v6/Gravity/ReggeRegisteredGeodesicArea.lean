import Gravity.ReggeGeodesicVariationLimit
import Gravity.ReggeProperAreaNormalization
import Gravity.ReggeMovedSharedHinge

/-! The three sides of a registered hinge are extracted from its actual
physical vertex matches and use the same geodesic families as its
intrinsic angle. Their proper area is differentiable at the normalized
flat state and equals the spatial proper measure there. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes RegisteredHingeArea
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 1000000

theorem SpacelikeAffineFacet.triangleProper_gram_pos (F : SpacelikeAffineFacet) (i : TriangleLabel) :
    0<(F.triangleProperParam i).gram.det := by
  cases i with
  | none =>
    change 0<((F.relabel (capSwap 0)).lowerProperParam 0).gram.det
    apply Real.sqrt_pos.mp
    change 0<((F.relabel (capSwap 0)).lowerProperParam 0).density
    rw [SpacelikeAffineFacet.lowerProper_density]
    exact Real.sqrt_pos.mpr ((F.relabel (capSwap 0)).lowerGram_pos 0)
  | some j =>
    change 0<(F.lowerProperParam j).gram.det
    apply Real.sqrt_pos.mp
    change 0<(F.lowerProperParam j).density
    rw [SpacelikeAffineFacet.lowerProper_density]
    exact Real.sqrt_pos.mpr (F.lowerGram_pos j)

theorem PhysicalDevelopedRegistry.anchorTriangle_gram_pos {T H : Type}
    (R : PhysicalDevelopedRegistry T H) (h : H) :
    0<(physicalAnchor R.A (R.ref h)).triangle.gram.det :=
  (R.A (R.ref h).1).facet.triangleProper_gram_pos (R.ref h).2

def PhysicalDevelopedRegistry.headIndex {T H : Type} (R : PhysicalDevelopedRegistry T H) (h : H) :
    Fin (R.walk h).length :=
  ⟨0,List.length_pos_of_mem ((R.covers h (R.ref h)).mpr (R.ref_on_hinge h))⟩

def PlaneIncidence.afterHingeVertex {P : PhysicalNormalPlane} (X : PlaneIncidence P)
    (v : Option (Fin 2)) : Vtx :=
  Classical.choose (X.triangleVertex_in_after v)

theorem PlaneIncidence.afterHingeVertex_physical {P : PhysicalNormalPlane} (X : PlaneIncidence P)
    (v : Option (Fin 2)) : X.after.vertex (X.afterHingeVertex v)=P.triangle.vertex v :=
  (Classical.choose_spec (X.triangleVertex_in_after v)).symm

def GeodesicHingePath.sideDatum {T H : Type} {R : PhysicalDevelopedRegistry T H} {h : H}
    {p : Coord→EdgeMetric Coord} (path : GeodesicHingePath R h p) (t : ℝ)
    (j k : Option (Fin 2)) : ℝ :=
  let X := R.indexedIncidence h (R.headIndex h)
  (path.E X.after (X.afterHingeVertex j) (X.afterHingeVertex k)).energy t

def GeodesicHingePath.threeSideData {T H : Type} {R : PhysicalDevelopedRegistry T H} {h : H}
    {p : Coord→EdgeMetric Coord} (path : GeodesicHingePath R h p) (t : ℝ) : Fin 3→ℝ :=
  ![path.sideDatum t none (some 0),path.sideDatum t none (some 1),path.sideDatum t (some 0) (some 1)]

def GeodesicHingePath.intrinsicArea {T H : Type} {R : PhysicalDevelopedRegistry T H} {h : H}
    {p : Coord→EdgeMetric Coord} (path : GeodesicHingePath R h p) (t : ℝ) : ℝ :=
  triangleArea (path.threeSideData t)

theorem GeodesicHingePath.sideDatum_flat {T H : Type} {R : PhysicalDevelopedRegistry T H} {h : H}
    {p : Coord→EdgeMetric Coord} (path : GeodesicHingePath R h p) (j k : Option (Fin 2)) :
    let P := (physicalAnchor R.A (R.ref h)).triangle
    path.sideDatum 0 j k=flatPair (P.vertex k-P.vertex j) (P.vertex k-P.vertex j) := by
  dsimp only
  unfold GeodesicHingePath.sideDatum
  let X := R.indexedIncidence h (R.headIndex h)
  change (path.E X.after (X.afterHingeVertex j) (X.afterHingeVertex k)).energy 0=_
  rw [actual_flat_edge_family_energy,path.base (R.headIndex h),path.dir (R.headIndex h),
    X.afterHingeVertex_physical j,X.afterHingeVertex_physical k]

theorem GeodesicHingePath.sideDatum_differentiable {T H : Type}
    {R : PhysicalDevelopedRegistry T H} {h : H}
    {p : Coord→EdgeMetric Coord} (path : GeodesicHingePath R h p) (j k : Option (Fin 2)) :
    DifferentiableAt ℝ (fun t => path.sideDatum t j k) 0 := by
  let i := R.headIndex h
  let X := R.indexedIncidence h i
  exact (physicalMoment_first_variation X.after _ _ (path.E X.after _ _)
    (path.start i _ _) (path.dir i _ _)).differentiableAt

theorem GeodesicHingePath.threeSideData_flat {T H : Type} {R : PhysicalDevelopedRegistry T H} {h : H}
    {p : Coord→EdgeMetric Coord} (path : GeodesicHingePath R h p) :
    path.threeSideData 0=(physicalAnchor R.A (R.ref h)).triangle.squaredSides := by
  simp only [GeodesicHingePath.threeSideData,ProperParam.squaredSides,path.sideDatum_flat]

theorem GeodesicHingePath.intrinsicArea_flat {T H : Type} {R : PhysicalDevelopedRegistry T H} {h : H}
    {p : Coord→EdgeMetric Coord} (path : GeodesicHingePath R h p) :
    path.intrinsicArea 0=(physicalAnchor R.A (R.ref h)).triangle.properArea := by
  rw [GeodesicHingePath.intrinsicArea,path.threeSideData_flat,ProperParam.properArea_eq_intrinsic]

theorem GeodesicHingePath.intrinsicArea_differentiable {T H : Type}
    {R : PhysicalDevelopedRegistry T H} {h : H} {p : Coord→EdgeMetric Coord}
    (path : GeodesicHingePath R h p) :
    DifferentiableAt ℝ path.intrinsicArea 0 := by
  have ha := path.sideDatum_differentiable none (some 0)
  have hb := path.sideDatum_differentiable none (some 1)
  have hc := path.sideDatum_differentiable (some 0) (some 1)
  have hGram : DifferentiableAt ℝ (fun t => gramDet (path.threeSideData t)) 0 :=
    (ha.mul hb).sub ((((ha.add hb).sub hc).div_const 2).pow 2)
  have hz : gramDet (path.threeSideData 0)≠0 := by
    rw [path.threeSideData_flat,ProperParam.squaredSides_gram]
    exact (R.anchorTriangle_gram_pos h).ne'
  exact (hGram.sqrt hz).div_const 2

theorem PhysicalFiniteRefinement.geodesicIntrinsicSampledAction_first_deriv
    {Q T E H : ℕ→Type} [∀ n, Fintype (H n)]
    (R : PhysicalFiniteRefinement Q T E H) (p : Coord→EdgeMetric Coord)
    (φ : Coord→ℝ) (z : ∀ n,H n→Ref 2)
    (path : ∀ n h,GeodesicHingePath (R.registry n) h p) (n : ℕ) :
    HasDerivAt (R.geodesicSampledAction p φ z path (fun n h => (path n h).intrinsicArea) n)
      (R.sampledLinearHingeSum p φ z n) 0 :=
  R.geodesicSampledAction_first_deriv p φ z path _ (fun n h => (path n h).intrinsicArea_differentiable)
    (fun n h => (path n h).intrinsicArea_flat) n


/-- On the source's smooth flat-background test histories, the exact
first derivative of both actual geodesic area and signed geodesic
angle has the already established physical sampled weak limit. -/
theorem physical_actual_geodesic_sampled_first_variation
    {Q T E H : ℕ→Type}
    [∀ n, Fintype (Q n)] [∀ n, Fintype (T n)] [∀ n, Fintype (E n)]
    [∀ n, Fintype (H n)] [∀ n, DecidableEq (H n)]
    (R : PhysicalFiniteRefinement Q T E H) (patch : Set Coord) (φ : Coord→ℝ)
    (Ash : UniformCausalShape R) (L C : ℝ) (hL : 0≤L) (hC : 0≤C)
    (A : PhysicalRefinementTest R patch φ C) (p : Coord→EdgeMetric Coord)
    (hp : ContDiff ℝ 2 p) (hSym : ∀ x u v,p x u v=p x v u) (hLip : metricLipschitzOn p patch L)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (z : ∀ n,H n→Ref 2)
    (M N κ Lt B Count : ℝ) (hM : 0≤M) (hN : 0≤N) (hκ : 0≤κ) (hLt : 0≤Lt) (hB : 0≤B)
    (scope : ActualSampledTaylorScope R patch φ C A p z M N κ)
    (lip_test : ∀ x y,|φ x-φ y|≤Lt*‖x-y‖) (sample_in_triangle : ∀ n h,z n h∈solid 2)
    (tangent_size : ∀ n h,
      ‖(physicalAnchor (R.registry n).A ((R.registry n).ref h)).triangle.tangent‖≤B*A.maxScale n)
    (count : ∀ n,((Fintype.card (H n) : ℕ):ℝ)*(A.maxScale n)^4≤Count)
    (path : ∀ n h,GeodesicHingePath (R.registry n) h p) :
    Tendsto (fun n => deriv (R.geodesicSampledAction p φ z path (fun n h => (path n h).intrinsicArea) n) 0)
      atTop
      (𝓝 (invariantVolumeFactor*
        (∫ x, classicalFlatScalar inverseBackground (fun y i j => p y (axis i) (axis j)) x*φ x))) :=
  physical_geodesicSampled_first_variation_weak_limit R patch φ Ash L C hL hC A p hp hSym hLip hφ hc z
    M N κ Lt B Count hM hN hκ hLt hB scope lip_test sample_in_triangle tangent_size count path _
    (fun n h => (path n h).intrinsicArea_differentiable)
    (fun n h => (path n h).intrinsicArea_flat)

end
end SAQG.Sections.Gravity.ReggeInterpolation
