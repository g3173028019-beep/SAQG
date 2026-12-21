import Causal.ActualAllHeightSpacelikeRays

/-! All strict measured branches persist in an open neighborhood of an
arbitrary genuinely registered length point, not only the distinguished
(1,2) reference. No shape or width uniformity is claimed here. -/
namespace SAQG.Causal.FacetTransport
open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 330000

theorem actual_closed_strict_branch_eventually (d : NorthLengthVariation) (C : ClosedBranchAt d) :
    ∀ᶠ q in 𝓝 d, ClosedBranchAt q := by
  have p := C.1.1
  have Q : ∀ᶠ q in 𝓝 d, EquatorBranchAt q := by
    refine ((varied_squared_length_continuous .old .new).continuousAt.eventually
      (eventually_gt_nhds p)).and ?_
    refine Filter.eventually_all.2 fun h => ?_
    have h0 := (C.1.2 h).1
    refine ((registered_pole_gram_smooth 1 d p.ne' _ _).continuousAt.eventually
      (eventually_gt_nhds h0)).and ?_
    refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
    obtain ⟨u,v,g⟩ := (C.1.2 h).2 a b
    have U : ContinuousAt (fun d => eqRaySq d h a) d :=
      (registered_star_gram_smooth 1 d p.ne' _ h0.ne' _ _).continuousAt
    have V : ContinuousAt (fun d => eqPoleSq d h b) d :=
      (registered_star_gram_smooth 1 d p.ne' _ h0.ne' _ _).continuousAt
    have G : ContinuousAt (fun d => eqCross d h a b) d :=
      (registered_star_gram_smooth 1 d p.ne' _ h0.ne' _ _).continuousAt
    exact (U.eventually (eventually_gt_nhds u)).and
      ((V.eventually (eventually_gt_nhds v)).and (((G.pow 2).sub (U.mul V)).eventually (eventually_gt_nhds g)))
  have P : ∀ᶠ q in 𝓝 d, PolarBranchAt q := by
    refine Filter.eventually_all.2 fun b => ?_
    have h0 := (C.2 b).1
    refine ((registered_pole_gram_smooth 1 d p.ne' _ _).continuousAt.eventually
      (eventually_gt_nhds h0)).and ?_
    refine Filter.eventually_all.2 fun k => ?_
    obtain ⟨u,v,g⟩ := (C.2 b).2 k
    have U : ContinuousAt (fun d => polarRayU d b k) d :=
      (registered_star_gram_smooth 1 d p.ne' _ h0.ne' _ _).continuousAt
    have V : ContinuousAt (fun d => polarRayV d b k) d :=
      (registered_star_gram_smooth 1 d p.ne' _ h0.ne' _ _).continuousAt
    have G : ContinuousAt (fun d => polarCross d b k) d :=
      (registered_star_gram_smooth 1 d p.ne' _ h0.ne' _ _).continuousAt
    exact (U.eventually (eventually_gt_nhds u)).and
      ((V.eventually (eventually_gt_nhds v)).and (((G.pow 2).sub (U.mul V)).eventually (eventually_gt_nhds g)))
  exact Q.and P

theorem actual_exterior_strict_branch_eventually (d : NorthLengthVariation) (B : ExteriorBranchAt d) :
    ∀ᶠ q in 𝓝 d, ExteriorBranchAt q := by
  refine Filter.eventually_all.2 fun h => ?_
  have ht := (B h).1
  refine ((actual_exterior_tangent_smooth 1 h).continuous.continuousAt.eventually (eventually_gt_nhds ht)).and ?_
  refine Filter.eventually_all.2 fun c => ?_
  by_cases hc : c∈hingeCells h.hinge
  · obtain ⟨u,v,g⟩ := (B h).2 c hc
    let GP (i j : TentVertex) := (actual_exterior_projected_gram_smooth 1 d h ht.ne' i j).continuousAt
    have U := (GP h.ray0 h.ray0).eventually (eventually_gt_nhds u)
    have V := (GP (h.ray1 c) (h.ray1 c)).eventually (eventually_gt_nhds v)
    have G := (((GP h.ray0 (h.ray1 c)).pow 2).sub
      ((GP h.ray0 h.ray0).mul (GP (h.ray1 c) (h.ray1 c)))).eventually (eventually_gt_nhds g)
    filter_upwards [U,V,G] with d hu hv hg
    exact fun _ => ⟨hu,hv,hg⟩
  · exact Eventually.of_forall (fun _ h' => False.elim (hc h'))

theorem actual_strict_length_branches_open_at (d : NorthLengthVariation) (C : ClosedBranchAt d)
    (B : ExteriorBranchAt d) : ∃ S : Set NorthLengthVariation, IsOpen S ∧ d∈S ∧
      ∀ q∈S, ClosedBranchAt q∧ExteriorBranchAt q := by
  obtain ⟨S,H,o,dS⟩ := mem_nhds_iff.1
    ((actual_closed_strict_branch_eventually d C).and (actual_exterior_strict_branch_eventually d B))
  exact ⟨S,o,dS,fun _ qS => H qS⟩

#print axioms actual_strict_length_branches_open_at
end
end SAQG.Causal.FacetTransport
