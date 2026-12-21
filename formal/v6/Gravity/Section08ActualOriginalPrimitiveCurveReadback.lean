import Gravity.Section08PrimitiveChartActualEdge
import Gravity.Section08ActualPhysicalCurveCollar

/-! Transfer the explicit common compact short-BVP size back to the
original registered cell chart by equality of the actual path AND
velocity. No shrinking bound on an arbitrary representation's scale
parameters is asserted or assumed. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP GeodesicRescaled
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 700

theorem original_registered_curve_velocity_uniform_physical_size
    {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
    (G : PhysicalGeodesicHistory R) (T₀ C : ℝ)
    (B : ActualCommonPrimitiveChart G.Γ G.g T₀ C 1 1)
    (n : ℕ) (q : Q n) (j k : Vtx) (c : Coord) (a t : ℝ)
    (ha : 0<a) (hδ : a≤B.δ) (ht : |t|≤T₀) (hc : ‖c‖≤C)
    (hh : (R.cell n q).S.h≤a)
    (hanchor : c∈convexHull ℝ (range (R.cell n q).S.vertex)) (s : UnitParam) :
    let U := G.edge n q j k
    let K := B.U.A+B.U.R
    ‖U.physicalCurve t s-(R.cell n q).S.vertex j‖≤a*K ∧
    ‖U.physicalVelocity t s‖≤a*K := by
  let S := (R.cell n q).S
  let b := normalizedHingeOriginOffset S a c j
  let d := normalizedHingeEdgeVector S a j k
  let p : CommonPhysicalControl Coord := (c,b,d)
  let U := B.U
  let W := G.edge n q j k
  have bounds := actual_normalized_incidence_control_bounds S a ha hh c hanchor j k
  have hb : a • b=S.vertex j-c := by
    rw [show b=a⁻¹ • (S.vertex j-c) from rfl,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  have hd : a • d=S.vertex k-S.vertex j := by
    rw [show d=a⁻¹ • (S.vertex k-S.vertex j) from rfl,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  obtain ⟨sa,oa,da,Γa,_⟩ := B.register a c b d t (by rwa [abs_of_pos ha]) hc bounds.1 bounds.2 ht
  have ox : U.origin (a,(p,t))=S.vertex j := by
    rw [show U.origin (a,(p,t))=c+a • b from oa,hb]
    abel
  have P : U.origin (a,(p,t))=W.origin t := ox.trans (G.start n q j k t).symm
  have D : U.scale (a,(p,t)) • U.direction (a,(p,t))=W.scale t • W.direction t := by
    rw [show U.scale (a,(p,t))=a from sa,show U.direction (a,(p,t))=d from da,hd,
      G.direction n q j k t]
  have E : U.origin (a,(p,t))+U.scale (a,(p,t)) • U.direction (a,(p,t))=
      W.origin t+W.scale t • W.direction t := by rw [P,D]
  have Γe (x : Coord) : U.Γ ((a,(p,t)),x)=W.Γ (t,x) :=
    (Γa x).trans (congrFun (G.connection n q j k) (t,x)).symm
  have same : U.physicalCurve (a,(p,t)) s=W.physicalCurve t s ∧
      U.physicalVelocity (a,(p,t)) s=W.physicalVelocity t s := by
    rcases le_total (U.physicalTube (a,(p,t))).r (W.physicalTube t).r with le | ge
    · exact U.same_edge_physical_curve_velocity_big_radius W (a,(p,t)) t P E Γe le s
    · obtain ⟨eA,eB⟩ := W.same_edge_physical_curve_velocity_big_radius U t (a,(p,t)) P.symm E.symm
        (fun x=>(Γe x).symm) ge s
      exact ⟨eA.symm,eB.symm⟩
  have Hp := U.actual_physical_path_origin_bound (a,(p,t)) s
  have Hv := U.actual_physical_path_speed_bound (a,(p,t)) s
  rw [same.1,ox,show U.scale (a,(p,t))=a from sa,abs_of_pos ha] at Hp
  rw [same.2,show U.scale (a,(p,t))=a from sa,abs_of_pos ha] at Hv
  exact ⟨Hp,Hv⟩

#print axioms original_registered_curve_velocity_uniform_physical_size
end
end SAQG.Sections.Gravity.ReggeInterpolation
