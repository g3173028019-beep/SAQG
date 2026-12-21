import Causal.ActualChronologicalRegistration

/-! At any point satisfying the true finite strict branch conditions,
the actual pole Schläfli identity has a common open proof, not just the
original 1→2 registration. In particular this applies to the next
registered chronological move. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 2400000

private theorem eventually_positive_pair_gap {d : NorthLengthVariation} {U V G : NorthLengthVariation→ℝ}
    (u : ContinuousAt U d) (v : ContinuousAt V d) (g : ContinuousAt G d)
    (hu : 0<U d) (hv : 0<V d) (hΔ : 0<(G d)^2-U d*V d) :
    ∀ᶠ q in 𝓝 d, 0<U q ∧ 0<V q ∧ 0<(G q)^2-U q*V q :=
  (u.eventually (eventually_gt_nhds hu)).and
    ((v.eventually (eventually_gt_nhds hv)).and
      (((g.pow 2).sub (u.mul v)).eventually (eventually_gt_nhds hΔ)))

theorem actual_branches_common_open_at (d : NorthLengthVariation)
    (C : ClosedBranchAt d) (B : ExteriorBranchAt d) :
    ∃ S : Set NorthLengthVariation, IsOpen S ∧ d∈S ∧ ∀ q∈S, ClosedBranchAt q∧ExteriorBranchAt q := by
  have p := C.1.1
  have P : ∀ᶠ q in 𝓝 d, 0<referenceVaried q .old .new :=
    (varied_squared_length_continuous .old .new).continuousAt.eventually (eventually_gt_nhds p)
  have QE : ∀ᶠ q in 𝓝 d, ∀ h : Fin 3, 0<registeredPoleGram q (northEquator h) (northEquator h) ∧
      ∀ a b : Bool, 0<eqRaySq q h a∧0<eqPoleSq q h b∧0<eqGap q h a b := by
    refine Filter.eventually_all.2 fun h => ?_
    have ph := (C.1.2 h).1
    have F := (registered_pole_gram_smooth 1 d p.ne' (northEquator h) (northEquator h)).continuousAt
    refine (F.eventually (eventually_gt_nhds ph)).and (Filter.eventually_all.2 fun a =>
      Filter.eventually_all.2 fun b => ?_)
    obtain ⟨u,v,g⟩ := (C.1.2 h).2 a b
    let D (i j : Link) := (registered_star_gram_smooth 1 d p.ne' (northEquator h) ph.ne' i j).continuousAt
    exact eventually_positive_pair_gap (D (otherEquator h a) (otherEquator h a))
      (D (starPole b) (starPole b)) (D (otherEquator h a) (starPole b)) u v g
  have QP : ∀ᶠ q in 𝓝 d, PolarBranchAt q := by
    refine Filter.eventually_all.2 fun b => ?_
    have ph := (C.2 b).1
    have F := (registered_pole_gram_smooth 1 d p.ne' (starPole b) (starPole b)).continuousAt
    refine (F.eventually (eventually_gt_nhds ph)).and (Filter.eventually_all.2 fun k => ?_)
    obtain ⟨u,v,g⟩ := (C.2 b).2 k
    let D (i j : Link) := (registered_star_gram_smooth 1 d p.ne' (starPole b) ph.ne' i j).continuousAt
    exact eventually_positive_pair_gap (D (polarIn k) (polarIn k))
      (D (polarOut k) (polarOut k)) (D (polarIn k) (polarOut k)) u v g
  have QB : ∀ᶠ q in 𝓝 d, ExteriorBranchAt q := by
    refine Filter.eventually_all.2 fun h => ?_
    have ph := (B h).1
    have F : ContinuousAt (fun q => registeredExteriorTangentDet q h) d := (actual_exterior_tangent_smooth 1 h).continuous.continuousAt
    refine (F.eventually (eventually_gt_nhds ph)).and (Filter.eventually_all.2 fun k => ?_)
    by_cases hk : k∈hingeCells h.hinge
    · obtain ⟨u,v,g⟩ := (B h).2 k hk
      let D (i j : TentVertex) := (actual_exterior_projected_gram_smooth 1 d h ph.ne' i j).continuousAt
      exact (eventually_positive_pair_gap (D h.ray0 h.ray0) (D (h.ray1 k) (h.ray1 k))
        (D h.ray0 (h.ray1 k)) u v g).mono (fun _ H _ => H)
    · exact Eventually.of_forall fun _ H => False.elim (hk H)
  have J : {q : NorthLengthVariation | ClosedBranchAt q∧ExteriorBranchAt q}∈𝓝 d :=
    ((P.and QE).and QP).and QB
  obtain ⟨S,hS,ho,hd⟩ := mem_nhds_iff.1 J
  exact ⟨S,ho,hd,fun _ hq => hS hq⟩

theorem actual_pole_equation_at_strict_lengths (d : NorthLengthVariation)
    (C : ClosedBranchAt d) (B : ExteriorBranchAt d) (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    actualPoleMap c a=ᶠ[𝓝 d] closedPoleWork c := by
  obtain ⟨S,ho,hd,H⟩ := actual_branches_common_open_at d C B
  have N : ∀ᶠ q in 𝓝 d, q∈S := ho.mem_nhds hd
  filter_upwards [N] with q hq
  obtain ⟨Cq,Bq⟩ := H q hq
  have Z := real_full_angular_residual_zero_of_registered_conormals c a q Cq Bq
    (fun s => ⟨buildActualRegisteredCellWitness S ho H q hq s⟩)
  have J := actual_pole_response_with_exterior c (registeredExteriorAction c a) q Cq
    ((actual_exterior_action_smooth 1 q Bq c a).differentiableAt (by norm_num))
  change actualPoleMap c a q=closedPoleWork c q+
    fullPoleAngularResidual c (registeredExteriorAction c a) q at J
  simpa only [Z,add_zero] using J

theorem actual_flat_pole_row_at_strict_lengths (d v : NorthLengthVariation)
    (C : ClosedBranchAt d) (B : ExteriorBranchAt d) (V : ∀ h, closedDefect d h=0)
    (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    fderiv ℝ (actualPoleMap c a) d v=c*∑ h : ClosedHingeIndex, closedAreaPole d h*closedDefectSlope d v h := by
  rw [(actual_pole_equation_at_strict_lengths d C B c a).fderiv_eq]
  have H := actual_closed_pole_work_derivative c d v C
  have W : ContDiffAt ℝ 1 (closedPoleWork c) d := by
    unfold closedPoleWork
    exact contDiffAt_const.mul (ContDiffAt.sum (fun h _ => (actual_closed_area_pole_smooth 1 d C h).mul
      (actual_closed_defect_smooth 1 d C h)))
  have J := actual_length_directional_derivative (closedPoleWork c) d v (W.differentiableAt (by norm_num))
  have E := J.unique H
  change fderiv ℝ (closedPoleWork c) d v=closedPoleRow c d v at E
  simpa only [closedPoleRow,V,mul_zero,zero_add] using E

theorem actual_chronological_pole_stationary (s : ActualChronologicalSpan) (c : ℝ)
    (a : RegisteredOpenHinge→ℝ) : actualPoleMap c a (chronReference s)=0 := by
  rw [(actual_pole_equation_at_strict_lengths (chronReference s) (actual_chronological_closed_branch s)
    (actual_chronological_exterior_branch s) c a).self_of_nhds]
  simp only [closedPoleWork,exact_chronological_closed_defects_zero,mul_zero,Finset.sum_const_zero]

#print axioms actual_branches_common_open_at
#print axioms actual_flat_pole_row_at_strict_lengths
#print axioms actual_chronological_pole_stationary
end
end SAQG.Causal.FacetTransport
