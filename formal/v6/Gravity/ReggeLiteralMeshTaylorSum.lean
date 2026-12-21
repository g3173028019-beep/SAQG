import Gravity.ReggeActualCircuitTaylorSum
import Gravity.ReggeUniformPrimitiveMeshWedge

/-! The original adaptive Taylor sum on the actual strict mesh, with
the normalized determinant margins and recovered-angle derivative
bounds discharged by the literal geometric hypotheses. The pointwise
metric/chart comparison and its true geodesic error are independent
inputs; this result does not assume the summed error itself. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set MeasureTheory AffineStar SimplexStokes
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1050000

theorem physical_geodesic_weighted_taylor_sum_from_literal_mesh
    {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
    [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (H n)]
    (Ashape : UniformCausalShape R) (G : PhysicalGeodesicHistory R)
    (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ) (t Cshape F Step RefB Rem Geo AreaB AreaDelta LinB : ℝ)
    (hCshape : 0<Cshape) (hF : 0≤F) (hStep : 0≤Step) (hRef : 0≤RefB)
    (hRem : 0≤Rem) (hGeo : 0≤Geo) (hArea : 0≤AreaB) (hDel : 0≤AreaDelta) (hLin : 0≤LinB)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤Cshape)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F) :
    ∃ δ : ℝ,0<δ ∧ ∃ K : ℝ,0≤K ∧ ∀ r≥0,∀ n,
      PhysicalCircuitTaylorInputs G z n t r δ Step RefB Rem Geo AreaB AreaDelta LinB →
      |G.sampledAction φ z n t-
        ∑ h : H n,2*φ (R.hingeSample z n h)*R.taylorFlatArea n h*
          (R.registry n).defect (G.taylorPerturbation t (R.hingeSample z n h)) h|≤
      (K*r^2)*(physicalAdaptiveCountConstant Cshape*(volume : Measure Coord).real (R.domain n)) := by
  obtain ⟨Cg,μ,A,hμ,hA,hBase,hCoef⟩ := Ashape.uniform_flat_primitive_wedges G Cshape hCshape shape
  exact physical_geodesic_weighted_taylor_sum_from_primitive_margins Ashape G z φ
    t Cshape Cg μ A F Step RefB Rem Geo AreaB AreaDelta LinB
    hCshape.le hμ hA hF hStep hRef hRem hGeo hArea hDel hLin shape testBound hBase hCoef

#print axioms physical_geodesic_weighted_taylor_sum_from_literal_mesh
end
end SAQG.Sections.Gravity.ReggeInterpolation
