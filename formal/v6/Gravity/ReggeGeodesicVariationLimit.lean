import Gravity.ReggeRegistryLengthJet
import Gravity.ReggeTaylorSampledLimit

/-! True short-geodesic signed length angles at the fixed flat background
give the same point-sampled first variation as the physical weak limit.
A C¹ area branch contributes only its actual flat proper area, since
the flat signed geodesic defect is exactly zero. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 1000000

structure GeodesicHingePath {T H : Type} (R : PhysicalDevelopedRegistry T H) (h : H)
    (p : Coord→EdgeMetric Coord) where
  E : AffineCell→Vtx→Vtx→FlatEdgeFamily Coord
  base : ∀ i j k u v,(E (R.indexedIncidence h i).after j k).G u v=flatPair u v
  pert : ∀ i j k,(E (R.indexedIncidence h i).after j k).k=p
  start : ∀ i j k,(E (R.indexedIncidence h i).after j k).s=(R.indexedIncidence h i).after.vertex j
  dir : ∀ i j k,(E (R.indexedIncidence h i).after j k).e=
      (R.indexedIncidence h i).after.vertex k-(R.indexedIncidence h i).after.vertex j
  pos : Fin (R.walk h).length→Bool
  strict : ∀ i, let X := R.indexedIncidence h; let j := finRotate _ i
    if pos i then 0<SignedGramAngle.orientedArea (X i).ray (X j).ray
    else SignedGramAngle.orientedArea (X i).ray (X j).ray<0
  gram : let P := physicalAnchor R.A (R.ref h); let x := P.triangle.tangent (refAxis 0)
    let y := P.triangle.tangent (refAxis 1)
    flatPair x x*flatPair y y-(flatPair x y)^2≠0

def GeodesicHingePath.defect {T H : Type} {R : PhysicalDevelopedRegistry T H} {h : H}
    {p : Coord→EdgeMetric Coord} (path : GeodesicHingePath R h p) (a : ℝ) : ℝ :=
  let P := physicalAnchor R.A (R.ref h)
  let X := R.indexedIncidence h
  ∑ i : Fin (R.walk h).length,P.actualEdgeWedge (X i).after
    (fun j k => (path.E (X i).after j k).energy a) (path.pos i) (X i).ray (X (finRotate _ i)).ray

theorem GeodesicHingePath.first_deriv {T H : Type} {R : PhysicalDevelopedRegistry T H} {h : H}
    {p : Coord→EdgeMetric Coord} (path : GeodesicHingePath R h p) :
    HasDerivAt path.defect (R.defect p h) 0 :=
  R.actual_geodesic_length_defect_first_deriv h p path.E path.base path.pert path.start
    path.dir path.pos path.strict path.gram

theorem GeodesicHingePath.defect_zero {T H : Type} {R : PhysicalDevelopedRegistry T H} {h : H}
    {p : Coord→EdgeMetric Coord} (path : GeodesicHingePath R h p) : path.defect 0=0 := by
  have he (i : Fin (R.walk h).length) :
      (fun j k => (path.E (R.indexedIncidence h i).after j k).energy 0)=
      (R.indexedIncidence h i).after.flatSquaredEdge := by
    funext j k
    rw [actual_flat_edge_family_energy,path.base i j k,path.dir i j k]
    rfl
  simp only [GeodesicHingePath.defect,he]
  exact indexed_flat_length_wedges_zero (R.indexedIncidence h) (finRotate _) path.pos path.strict

variable {Q T E H : ℕ→Type}

def PhysicalFiniteRefinement.geodesicSampledAction [∀ n, Fintype (H n)]
    (R : PhysicalFiniteRefinement Q T E H) (p : Coord→EdgeMetric Coord)
    (φ : Coord→ℝ) (z : ∀ n,H n→Ref 2)
    (path : ∀ n h,GeodesicHingePath (R.registry n) h p)
    (area : ∀ n,H n→ℝ→ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  ∑ h : H n,2*φ (R.hingeSample z n h)*area n h a*(path n h).defect a

theorem PhysicalFiniteRefinement.geodesicSampledAction_first_deriv [∀ n, Fintype (H n)]
    (R : PhysicalFiniteRefinement Q T E H) (p : Coord→EdgeMetric Coord)
    (φ : Coord→ℝ) (z : ∀ n,H n→Ref 2)
    (path : ∀ n h,GeodesicHingePath (R.registry n) h p)
    (area : ∀ n,H n→ℝ→ℝ)
    (hA : ∀ n h,DifferentiableAt ℝ (area n h) 0)
    (hA₀ : ∀ n h,area n h 0=(physicalAnchor (R.registry n).A ((R.registry n).ref h)).triangle.properArea)
    (n : ℕ) :
    HasDerivAt (R.geodesicSampledAction p φ z path area n) (R.sampledLinearHingeSum p φ z n) 0 := by
  have h₁ (h : H n) :
      HasDerivAt (fun a => 2*φ (R.hingeSample z n h)*area n h a*(path n h).defect a)
      (2*(R.registry n).defect p h*φ (R.hingeSample z n h)*
        (physicalAnchor (R.registry n).A ((R.registry n).ref h)).triangle.properArea) 0 := by
    have hp := ((hA n h).hasDerivAt.const_mul (2*φ (R.hingeSample z n h))).mul (path n h).first_deriv
    convert hp using 1
    rw [(path n h).defect_zero,hA₀ n h]
    ring
  have hh := HasDerivAt.sum (u:=Finset.univ) (fun h _ => h₁ h)
  convert hh using 1
  · funext a
    simp [PhysicalFiniteRefinement.geodesicSampledAction]
  · unfold PhysicalFiniteRefinement.sampledLinearHingeSum
    apply Finset.sum_congr rfl
    intro h _
    simp only [PhysicalFiniteRefinement.hingeSample] <;> ring

theorem physical_geodesicSampled_first_variation_weak_limit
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
    (path : ∀ n h,GeodesicHingePath (R.registry n) h p)
    (area : ∀ n,H n→ℝ→ℝ)
    (hA : ∀ n h,DifferentiableAt ℝ (area n h) 0)
    (hA₀ : ∀ n h,area n h 0=(physicalAnchor (R.registry n).A ((R.registry n).ref h)).triangle.properArea) :
    Tendsto (fun n => deriv (R.geodesicSampledAction p φ z path area n) 0) atTop
      (𝓝 (invariantVolumeFactor*
        (∫ x, classicalFlatScalar inverseBackground (fun y i j => p y (axis i) (axis j)) x*φ x))) := by
  have hEq : (fun n => deriv (R.geodesicSampledAction p φ z path area n) 0)=
      R.sampledLinearHingeSum p φ z := by
    funext n
    exact (R.geodesicSampledAction_first_deriv p φ z path area hA hA₀ n).deriv
  rw [hEq]
  exact physical_sampled_from_affine_cancellation R patch φ Ash L C hL hC A p hp hSym hLip hφ hc
    z M N κ Lt B Count hM hN hκ hLt hB scope lip_test sample_in_triangle tangent_size count

end
end SAQG.Sections.Gravity.ReggeInterpolation
