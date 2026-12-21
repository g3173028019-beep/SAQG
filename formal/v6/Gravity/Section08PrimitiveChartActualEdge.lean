import Gravity.Section08PhysicalKoszulRegularity
import Gravity.Section08CommonRegisteredGeodesicReadback
import Gravity.Section08WideMovingOriginScaleJet

/-! Same native incidence edge: membership of the anchor in the actual
simplex gives the bounded offset, the unit edge shape bounds give the
direction, and uniqueness of the actual BVP identifies the physical sample.
The affine scale derivative is proved on the very same normalized energy. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP GeodesicRescaled
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000

theorem actual_normalized_incidence_control_bounds (S : AffineCell) (a : ℝ)
    (ha : 0<a) (hscale : S.h≤a) (c : Coord)
    (hc : c∈convexHull ℝ (range S.vertex)) (j k : Vtx) :
    ‖normalizedHingeOriginOffset S a c j‖≤1 ∧ ‖normalizedHingeEdgeVector S a j k‖≤1 := by
  have D : convexHull ℝ (range S.vertex)⊆Metric.closedBall (S.vertex j) S.h := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨l,rfl⟩
    exact mem_closedBall.mpr (by rw [dist_eq_norm]; exact S.side_length_le j l)
  have B : ‖S.vertex j-c‖≤S.h := by
    have h := mem_closedBall.mp (D hc)
    rwa [dist_comm,dist_eq_norm] at h
  constructor
  · rw [normalizedHingeOriginOffset,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ha]
    calc
      _ ≤ a⁻¹*a := mul_le_mul_of_nonneg_left (B.trans hscale) (inv_nonneg.mpr ha.le)
      _ = 1 := inv_mul_cancel₀ ha.ne'
  · rw [normalizedHingeEdgeVector,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ha]
    calc
      _ ≤ a⁻¹*a := mul_le_mul_of_nonneg_left ((S.side_length_le j k).trans hscale) (inv_nonneg.mpr ha.le)
      _ = 1 := inv_mul_cancel₀ ha.ne'

theorem original_primitive_chart_geodesic_actual_edge
    {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}
    (G : PhysicalGeodesicHistory R) (T₀ C : ℝ)
    (B : ActualCommonPrimitiveChart G.Γ G.g T₀ C 1 1)
    (n : ℕ) (q : Q n) (j k : Vtx) (c : Coord) (a t : ℝ)
    (ha : 0<a) (hδ : a≤B.δ) (ht : |t|≤T₀) (hc : ‖c‖≤C)
    (hh : (R.cell n q).S.h≤a)
    (hanchor : c∈convexHull ℝ (range (R.cell n q).S.vertex))
    (g1 : ContDiff ℝ 1 G.g) :
    let S := (R.cell n q).S
    let b := normalizedHingeOriginOffset S a c j
    let d := normalizedHingeEdgeVector S a j k
    let p : CommonPhysicalControl Coord := (c,b,d)
    B.U.normalizedEnergy (a,(p,t))=(a^2)⁻¹*G.squaredEdges n q t j k ∧
      B.U.normalizedEnergy (0,(p,t))=G.g (t,c) d d ∧
      HasDerivAt (fun s=>B.U.normalizedEnergy (s,(p,t)))
        (a⁻¹*((a^2)⁻¹*physicalMoment S (fun x=>fderiv ℝ (fun y=>G.g (t,y)) c (x-c)) j k)) 0 := by
  let S := (R.cell n q).S
  let b := normalizedHingeOriginOffset S a c j
  let d := normalizedHingeEdgeVector S a j k
  let p : CommonPhysicalControl Coord := (c,b,d)
  let U := B.U
  let W := G.edge n q j k
  change U.normalizedEnergy (a,(p,t))=(a^2)⁻¹*W.physicalEnergy t ∧
    U.normalizedEnergy (0,(p,t))=G.g (t,c) d d ∧
    HasDerivAt (fun s=>U.normalizedEnergy (s,(p,t)))
      (a⁻¹*((a^2)⁻¹*physicalMoment S (fun x=>fderiv ℝ (fun y=>G.g (t,y)) c (x-c)) j k)) 0
  have bounds := actual_normalized_incidence_control_bounds S a ha hh c hanchor j k
  have hb : a • b=S.vertex j-c := by
    rw [show b=a⁻¹ • (S.vertex j-c) from rfl,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  have hd : a • d=S.vertex k-S.vertex j := by
    rw [show d=a⁻¹ • (S.vertex k-S.vertex j) from rfl,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  obtain ⟨sa,oa,da,Γa,ga⟩ := B.register a c b d t (by rwa [abs_of_pos ha]) hc bounds.1 bounds.2 ht
  obtain ⟨s0,o0,d0,_,g0⟩ :=
    B.register 0 c b d t (by simpa only [abs_zero] using B.positive.le) hc bounds.1 bounds.2 ht
  refine ⟨?_,?_,?_⟩
  · have P : U.origin (a,(p,t))=W.origin t := by
      rw [show U.origin (a,(p,t))=c+a • b from oa,hb,G.start n q j k t]
      change c+(S.vertex j-c)=S.vertex j
      abel
    have D : U.scale (a,(p,t)) • U.direction (a,(p,t))=W.scale t • W.direction t := by
      rw [show U.scale (a,(p,t))=a from sa,show U.direction (a,(p,t))=d from da,hd,
        G.direction n q j k t]
    have same := U.same_edge_physical_energy W (a,(p,t)) t P (by rw [P,D])
      (fun x=>(Γa x).trans (congrFun (G.connection n q j k) (t,x)).symm)
      (fun x=>(ga x).trans (congrFun (G.metric n q j k) (t,x)).symm)
    rw [←same,U.physicalEnergy_eq_scaled,show U.scale (a,(p,t))=a from sa,
      ←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ha.ne'),one_mul]
  · rw [U.normalizedEnergy_zero _ s0,show U.origin (0,(p,t))=c+(0:ℝ) • b from o0,
      zero_smul,add_zero,show U.direction (0,(p,t))=d from d0,g0]
  · have reg : ∀ᶠ s in 𝓝 (0:ℝ), U.scale (s,(p,t))=s ∧
        U.origin (s,(p,t))=c+s • b ∧ U.direction (s,(p,t))=d ∧
        ∀ x,U.g ((s,(p,t)),x)=G.g (t,x) := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) B.positive] with s hs
      have hs₀ : |s|≤B.δ := (by simpa [Real.norm_eq_abs] using (mem_ball_zero_iff.mp hs).le)
      obtain ⟨hS,hO,hD,_,hg⟩ := B.register s c b d t hs₀ hc bounds.1 bounds.2 ht
      exact ⟨hS,hO,hD,hg⟩
    have metr : ∀ᶠ s in 𝓝 (0:ℝ),∃ Z : WideMetricTubeBounds U (s,(p,t)),Z.M≤B.M ∧ Z.κ≤B.κ := by
      apply Eventually.of_forall
      intro s
      obtain ⟨Z,hM,hκ⟩ := B.bound_tube (s,(p,t))
      exact ⟨Z,hM.le,hκ.le⟩
    have cg : ContDiff ℝ 1 (fun x=>G.g (t,x)) :=
      g1.comp (contDiff_const.prodMk contDiff_id)
    have cs : ContDiff ℝ 1 (fun x=>G.g (t,x) d d) :=
      (cg.clm_apply contDiff_const).clm_apply contDiff_const
    have V := U.wide_actual_moving_origin_scale_derivative (p,t) c b d (fun x=>G.g (t,x))
      B.M B.κ B.metric_nonneg reg metr cs
    have hD (v : Coord) : fderiv ℝ (fun x=>G.g (t,x) d d) c v=
        fderiv ℝ (fun x=>G.g (t,x)) c v d d :=
      FlatDevelopedJet.twice_eval_fderiv _ c v d d (cg.differentiable (by decide) c)
    rw [hD] at V
    rw [actual_normalized_affine_hinge_moment S a ha.ne' c j k,←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
    exact V

#print axioms actual_normalized_incidence_control_bounds
#print axioms original_primitive_chart_geodesic_actual_edge
end
end SAQG.Sections.Gravity.ReggeInterpolation
