import Gravity.Section08PrimitiveChartActualEdge
import Gravity.ReggeAdaptiveHingeGeometry
import Gravity.ReggeTaylorSampledLimit

/-! Original paper lines 2221–2228: the actual squared geodesic sides on
all sufficiently small incident edges admit the original frozen/affine
expansion uniformly through three time derivatives. No arbitrary common
length-chart parameter family or bounds on derivatives of geodesics are
input. The compact coordinate window and physical strict assumptions are
kept distinct from the later angular square-root/boost branch. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar SimplexStokes GeodesicBVP GeodesicRescaled GeodesicScaleTaylor
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem original_actual_joint_normalized_hinge_side_jets
    {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
    (G : PhysicalGeodesicHistory R) (g6 : ContDiff ℝ 6 G.g)
    (nd : ∀ p,(frozenCovectorMatrix (G.g p)).det≠0)
    (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (C T₀ r : ℝ) (hC : 0≤C) (hT : 0≤T₀) (hrt : r<T₀)
    (anchor : ∀ n h,‖R.hingeSample z n h‖≤C) :
    ∃ δ>0,∀ k≤(3:ℕ),∃ K≥0,∀ n (h : H n), let a := (R.registry n).localHingeScale h
      let c := R.hingeSample z n h
      a≤δ → ∀ (i : Fin ((R.registry n).walk h).length) (l j : Vtx) t, |t|≤r →
      |iteratedDeriv k (fun u=>G.taylorActualLengths n h u i l j) t-
        iteratedDeriv k (fun u=>G.taylorFrozenLengths n h u c i l j) t-
        iteratedDeriv k (fun u=>G.taylorAffineTerm n h u c i l j) t|≤K*a^2 := by
  obtain ⟨W⟩ := original_smooth_metric_common_BVP G g6 nd T₀ C 1 1 hT hC zero_le_one zero_le_one
  let P := closedBall (0:Coord) C ×ˢ (closedBall (0:Coord) 1 ×ˢ closedBall (0:Coord) 1)
  have cP : IsCompact P := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine ⟨W.δ,W.positive,?_⟩
  intro k hk
  obtain ⟨K,hK,H⟩ := common_compact_affine_scale_time_jets W.U.normalizedEnergy
    W.joint_normalized_C5 P cP W.δ T₀ W.positive.le k hk
  refine ⟨K/2,by positivity,?_⟩
  intro n h a c haδ i l j t ht
  let D := R.registry n
  let q := R.incidentCell n h i
  let S := (R.cell n q).S
  have eS : S=(D.indexedIncidence h i).after := R.incidentCell_matches n h i
  have ha : 0<a := D.localHingeScale_pos h
  have hh : S.h≤a := by rw [eS]; exact D.indexedAfter_size_le_hingeScale h i
  have hc : ‖c‖≤C := anchor n h
  have hrH : c∈convexHull ℝ (range S.vertex) := by
    rw [eS,←(D.indexedIncidence h i).after.physicalSimplex_eq_registeredHull]
    exact (D.indexedIncidence h i).triangle_in_after_simplex (z n h) (hz n h)
  let b := normalizedHingeOriginOffset S a c l
  let d := normalizedHingeEdgeVector S a l j
  let p : CommonPhysicalControl Coord := (c,b,d)
  have norms := actual_normalized_incidence_control_bounds S a ha hh c hrH l j
  have pP : p∈P :=
    ⟨mem_closedBall_zero_iff.mpr hc,mem_closedBall_zero_iff.mpr norms.1,
      mem_closedBall_zero_iff.mpr norms.2⟩
  have tt : t∈Ioo (-T₀) T₀ := by
    have J := abs_le.mp ht
    exact ⟨by linarith only [J.1,hrt],by linarith only [J.2,hrt]⟩
  have memA : a∈Icc (-W.δ) W.δ := ⟨by linarith [W.positive],haδ⟩
  have G1 : ContDiff ℝ 1 G.g := g6.of_le (by decide)
  have edge (u : ℝ) (hu : u∈Ioo (-T₀) T₀) :=
    original_primitive_chart_geodesic_actual_edge G T₀ C W n q l j c a u ha haδ
      (abs_le.mpr ⟨hu.1.le,hu.2.le⟩) hc hh hrH G1
  have phys : (fun u=>W.U.normalizedEnergy (a,(p,u)))=ᶠ[𝓝 t]
        (fun u=>G.taylorActualLengths n h u i l j) := by
    filter_upwards [isOpen_Ioo.mem_nhds tt] with u hu
    exact (edge u hu).1
  have fr : (fun u=>W.U.normalizedEnergy (0,(p,u)))=ᶠ[𝓝 t]
        (fun u=>G.taylorFrozenLengths n h u c i l j) := by
    filter_upwards [isOpen_Ioo.mem_nhds tt] with u hu
    rw [(edge u hu).2.1]
    change G.g (u,c) d d=(a^2)⁻¹*G.g (u,c)
      ((D.indexedIncidence h i).after.vertex j-(D.indexedIncidence h i).after.vertex l)
      ((D.indexedIncidence h i).after.vertex j-(D.indexedIncidence h i).after.vertex l)
    unfold d normalizedHingeEdgeVector
    rw [eS,map_smul (G.g (u,c))]
    have E : ∀ (L : Coord→L[ℝ]ℝ) (v : Coord),(a⁻¹ • L) v=a⁻¹*L v := fun _ _=>rfl
    rw [E,map_smul,smul_eq_mul,←mul_assoc,←mul_inv,←pow_two]
  have fo : (fun u=>deriv (fun s=>W.U.normalizedEnergy (s,(p,u))) 0)=ᶠ[𝓝 t]
        (fun u=>a⁻¹*G.taylorAffineTerm n h u c i l j) := by
    filter_upwards [isOpen_Ioo.mem_nhds tt] with u hu
    rw [(edge u hu).2.2.deriv]
    change a⁻¹*((a^2)⁻¹*physicalMoment S _ l j)=a⁻¹*((a^2)⁻¹*physicalMoment
      (D.indexedIncidence h i).after _ l j)
    rw [eS]
  have hB := H p pP a memA t (Ioo_subset_Icc_self tt)
  rw [phys.iteratedDeriv_eq k,fr.iteratedDeriv_eq k,fo.iteratedDeriv_eq k] at hB
  have J : iteratedDeriv k (fun u=>a⁻¹*G.taylorAffineTerm n h u c i l j) t=
      a⁻¹*iteratedDeriv k (fun u=>G.taylorAffineTerm n h u c i l j) t := by
    exact iteratedDeriv_const_mul_field (n:=k) (x:=t) a⁻¹ (fun u=>G.taylorAffineTerm n h u c i l j)
  rw [J,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul] at hB
  convert hB using 1
  ring

#print axioms original_actual_joint_normalized_hinge_side_jets
end
end SAQG.Sections.Gravity.ReggeInterpolation
