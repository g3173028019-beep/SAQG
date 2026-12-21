import Gravity.ReggeActualCircuitTaylorSum
import Gravity.ReggeDefectScale

/-! The path remainder in the actual registered action's Taylor data
is exactly the physical fixed-endpoint BVP energy error, normalized by
the maximum incident cell scale. Edges need not all use that scale;
it suffices that each actual short-edge tube is scaled no larger. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar GeodesicRescaled GeodesicEdge GeodesicBVP
open scoped Interval
noncomputable section
set_option maxHeartbeats 1050000

private theorem actualHistory_straightPhysicalEnergy_eq {P : Type}
    (U : UniformChart P Coord) (p : P) (S : AffineCell) (j k : Vtx)
    (g : Coord→EdgeMetric Coord) (origin : U.origin p=S.vertex j)
    (edge : U.scale p • U.direction p=S.vertex k-S.vertex j)
    (metric : ∀ x,U.g (p,x)=g x) :
    U.straightPhysicalEnergy p=physicalMoment S g j k := by
  unfold UniformChart.straightPhysicalEnergy physicalMoment edgeEnergy
  apply intervalIntegral.integral_congr
  intro t _
  change U.g (p,U.place p (straight 0 (U.direction p) t))
      (U.scale p • U.direction p) (U.scale p • U.direction p)=_
  have h : U.place p (straight 0 (U.direction p) t)=S.along j k t := by
    unfold UniformChart.place straight AffineCell.along
    rw [origin,zero_add,smul_comm (U.scale p) t,edge]
  rw [h,edge,metric]

private theorem actualHistory_moment_sub (S : AffineCell) (p q : Coord→EdgeMetric Coord)
    (hp : Continuous p) (hq : Continuous q) (j k : Vtx) :
    physicalMoment S (fun x => p x-q x) j k=physicalMoment S p j k-physicalMoment S q j k := by
  simp only [physicalMoment_normalize,affineCell_moment_sub S p q hp hq,mul_sub]

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem PhysicalGeodesicHistory.taylorPathError_component_eq
    (G : PhysicalGeodesicHistory R) (n : ℕ) (h : H n) (t : ℝ) (c : Coord)
    (hg : Continuous (fun x => G.g (t,x)))
    (i : Fin ((R.registry n).walk h).length) (j k : Vtx) :
    let W := G.edge n (R.incidentCell n h i) j k
    let a := (R.registry n).localHingeScale h
    G.taylorPathError n h t c i j k=(a^2)⁻¹*(W.physicalEnergy t-W.straightPhysicalEnergy t) := by
  intro W a
  let q := R.incidentCell n h i
  let S := ((R.registry n).indexedIncidence h i).after
  let e := S.vertex k-S.vertex j
  have heq : (R.cell n q).S=S := R.incidentCell_matches n h i
  have hstart : W.origin t=S.vertex j := by rw [←heq]; exact G.start n q j k t
  have hed : W.scale t • W.direction t=e := by
    change W.scale t • W.direction t=S.vertex k-S.vertex j
    rw [←heq]
    exact G.direction n q j k t
  have hm (x : Coord) : W.g (t,x)=G.g (t,x) := congrFun (G.metric n q j k) (t,x)
  have hW := actualHistory_straightPhysicalEnergy_eq W t S j k
    (fun x => G.g (t,x)) hstart hed hm
  have hconst : physicalMoment S (fun _ => G.g (t,c)) j k=G.g (t,c) e e := by
    unfold physicalMoment
    simp [intervalIntegral.integral_const,e]
  have hdiff := actualHistory_moment_sub S (fun x => G.g (t,x)) (fun _ => G.g (t,c))
    hg continuous_const j k
  have hde : G.taylorAffineTerm n h t c+G.taylorMetricTail n h t c=
      normalizedPhysicalMomentDirection ((R.registry n).indexedIncidence h) a
        (G.taylorPerturbation t c) := by
    unfold PhysicalGeodesicHistory.taylorMetricTail
    abel
  unfold PhysicalGeodesicHistory.taylorPathError
  rw [hde,hW]
  change (a^2)⁻¹*W.physicalEnergy t-((a^2)⁻¹*G.g (t,c) e e+
    (a^2)⁻¹*physicalMoment S (fun x => G.g (t,x)-G.g (t,c)) j k)=_
  rw [hdiff,hconst]
  ring

#print axioms PhysicalGeodesicHistory.taylorPathError_component_eq
end
end SAQG.Sections.Gravity.ReggeInterpolation
