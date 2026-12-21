import Causal.RegisteredExterior

/-! Actual strict Lorentzian margins for the 42 exterior wedge
occurrences at the same developed reference. There are 24 open hinges
and 42 incident cell occurrences, not 24 independent angle velocities. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology BigOperators
noncomputable section

def ExteriorGramStrictOf {K : Type*} [Field K] [LT K] (sq : TentVertex→TentVertex→K)
    (h : RegisteredOpenHinge) (c : Bool×Fin 3) : Prop :=
  let P := registeredExteriorGramOf sq h
  0<P h.ray0 h.ray0 ∧ 0<P (h.ray1 c) (h.ray1 c) ∧
    0<(P h.ray0 (h.ray1 c))^2-P h.ray0 h.ray0*P (h.ray1 c) (h.ray1 c)

instance decidableExteriorGramStrictOf {K : Type*} [Field K] [LT K] [DecidableLT K]
    (sq : TentVertex→TentVertex→K) (h : RegisteredOpenHinge) (c : Bool×Fin 3) :
    Decidable (ExteriorGramStrictOf sq h c) := by unfold ExteriorGramStrictOf; infer_instance

set_option maxHeartbeats 3000000 in
theorem actual_rational_exterior_wedge_margins :
    ∀ (h : RegisteredOpenHinge) (c : Bool×Fin 3), c∈hingeCells h.hinge →
      ExteriorGramStrictOf (referenceSquared ℚ) h c := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem actual_rational_exterior_tangent_margins :
    ∀ (h : RegisteredOpenHinge), 0<registeredExteriorTangentDetOf (referenceSquared ℚ) h := by
  decide +kernel

def registeredExteriorTangentDet (d : NorthLengthVariation) (h : RegisteredOpenHinge) : ℝ :=
  registeredExteriorTangentDetOf (referenceVaried d) h

theorem exterior_reference_gram_cast (h : RegisteredOpenHinge) (r s : TentVertex) :
    registeredExteriorGram 0 h r s = ((registeredExteriorGramOf (K:=ℚ) (referenceSquared ℚ) h r s : ℚ):ℝ) := by
  unfold registeredExteriorGram registeredExteriorGramOf
  dsimp only
  simp only [zero_variation_is_registered_reference]
  push_cast
  rfl

theorem exterior_reference_tangent_cast (h : RegisteredOpenHinge) :
    registeredExteriorTangentDet 0 h = ((registeredExteriorTangentDetOf (K:=ℚ) (referenceSquared ℚ) h : ℚ):ℝ) := by
  unfold registeredExteriorTangentDet registeredExteriorTangentDetOf
  dsimp only
  simp only [zero_variation_is_registered_reference]
  push_cast
  rfl

theorem actual_real_exterior_tangent_margins (h : RegisteredOpenHinge) :
    0<registeredExteriorTangentDet 0 h := by
  rw [exterior_reference_tangent_cast]
  exact_mod_cast actual_rational_exterior_tangent_margins h

theorem actual_real_exterior_wedge_margins (h : RegisteredOpenHinge) (c : Bool×Fin 3)
    (hc : c∈hingeCells h.hinge) :
    ExteriorGramStrictOf (referenceVaried (0:NorthLengthVariation)) h c := by
  obtain ⟨U,V,C⟩ := actual_rational_exterior_wedge_margins h c hc
  change 0<registeredExteriorGram 0 h h.ray0 h.ray0 ∧
    0<registeredExteriorGram 0 h (h.ray1 c) (h.ray1 c) ∧
    0<(registeredExteriorGram 0 h h.ray0 (h.ray1 c))^2-
        registeredExteriorGram 0 h h.ray0 h.ray0*registeredExteriorGram 0 h (h.ray1 c) (h.ray1 c)
  simp only [exterior_reference_gram_cast]
  exact ⟨by exact_mod_cast U,by exact_mod_cast V,by exact_mod_cast C⟩

def exteriorApex (d : NorthLengthVariation) (h : RegisteredOpenHinge) (i j : TentVertex) : ℝ :=
  apexGram (referenceVaried d) h.base i j

theorem actual_exterior_apex_smooth (n : WithTop ℕ∞) (h : RegisteredOpenHinge) (i j : TentVertex) :
    ContDiff ℝ n (fun d => exteriorApex d h i j) := by
  unfold exteriorApex apexGram
  exact (((north_length_entry_smooth n h.base i).add (north_length_entry_smooth n h.base j)).sub
    (north_length_entry_smooth n i j)).div_const 2

theorem actual_exterior_tangent_smooth (n : WithTop ℕ∞) (h : RegisteredOpenHinge) :
    ContDiff ℝ n (fun d => registeredExteriorTangentDet d h) := by
  let i : TentVertex := .shell h.edge.first
  let j : TentVertex := .shell h.edge.second
  exact ((actual_exterior_apex_smooth n h i i).mul (actual_exterior_apex_smooth n h j j)).sub
    ((actual_exterior_apex_smooth n h i j).pow 2)

theorem actual_exterior_projected_gram_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    (h : RegisteredOpenHinge) (hd : registeredExteriorTangentDet d h≠0) (r s : TentVertex) :
    ContDiffAt ℝ n (fun q => registeredExteriorGram q h r s) d := by
  let i : TentVertex := .shell h.edge.first
  let j : TentVertex := .shell h.edge.second
  let E := actual_exterior_apex_smooth n h
  have v₀ := ((E j j).mul (E r i)).mul (E i s)
  have v₁ := (E i j).mul (((E r i).mul (E j s)).add ((E r j).mul (E i s)))
  have v₂ := ((E i i).mul (E r j)).mul (E j s)
  exact (E r s).contDiffAt.sub (((v₀.sub v₁).add v₂).contDiffAt.div
    (actual_exterior_tangent_smooth n h).contDiffAt hd)

abbrev ExteriorBranchAt (d : NorthLengthVariation) : Prop :=
  ∀ h : RegisteredOpenHinge, 0<registeredExteriorTangentDet d h ∧
    ∀ c∈hingeCells h.hinge, ExteriorGramStrictOf (referenceVaried d) h c

theorem actual_exterior_branch_eventually_open :
    ∀ᶠ d : NorthLengthVariation in 𝓝 0, ExteriorBranchAt d := by
  refine Filter.eventually_all.2 fun h => ?_
  have ht := actual_real_exterior_tangent_margins h
  refine Filter.Eventually.and ((actual_exterior_tangent_smooth 1 h).continuous.continuousAt.eventually
    (eventually_gt_nhds ht)) ?_
  refine Filter.eventually_all.2 fun c => ?_
  by_cases hc : c∈hingeCells h.hinge
  · obtain ⟨u,v,g⟩ := actual_real_exterior_wedge_margins h c hc
    let GP (i j : TentVertex) := (actual_exterior_projected_gram_smooth 1 0 h ht.ne' i j).continuousAt
    have HU := (GP h.ray0 h.ray0).eventually (eventually_gt_nhds u)
    have HV := (GP (h.ray1 c) (h.ray1 c)).eventually (eventually_gt_nhds v)
    have HG := (((GP h.ray0 (h.ray1 c)).pow 2).sub
      ((GP h.ray0 h.ray0).mul (GP (h.ray1 c) (h.ray1 c)))).eventually (eventually_gt_nhds g)
    filter_upwards [HU,HV,HG] with d hu hv hg
    exact fun _ => ⟨hu,hv,hg⟩
  · exact Eventually.of_forall fun d h' => False.elim (hc h')

theorem actual_open_and_interior_common_neighborhood :
    ∃ S : Set NorthLengthVariation, IsOpen S ∧ (0:NorthLengthVariation)∈S ∧
      ∀ d∈S, ClosedBranchAt d ∧ ExteriorBranchAt d := by
  obtain ⟨S,ho,h0,hS⟩ := actual_all_closed_stars_common_open
  have HS : ∀ᶠ d in 𝓝 (0:NorthLengthVariation), d∈S := ho.mem_nhds h0
  have E := (HS.mono fun d hd => hS d hd).and actual_exterior_branch_eventually_open
  obtain ⟨T,hT,ht,h0'⟩ := mem_nhds_iff.1 E
  exact ⟨T,ht,h0',fun _ hd => hT hd⟩

theorem actual_exterior_area_discriminant (d : NorthLengthVariation) (h : RegisteredOpenHinge) :
    triangleDiscriminant (referenceVaried d h.base (.shell h.edge.first))
      (referenceVaried d h.base (.shell h.edge.second))
      (referenceVaried d (.shell h.edge.first) (.shell h.edge.second)) =
      4*registeredExteriorTangentDet d h := by
  unfold registeredExteriorTangentDet registeredExteriorTangentDetOf triangleDiscriminant
  dsimp only
  rw [referenceLength_diag,referenceLength_diag]
  ring

theorem actual_exterior_area_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation) (h : RegisteredOpenHinge)
    (p : 0<registeredExteriorTangentDet d h) :
    ContDiffAt ℝ n (fun q => registeredExteriorArea q h) d := by
  have D : ContDiffAt ℝ n (fun q => 4*registeredExteriorTangentDet q h) d :=
    contDiffAt_const.mul (actual_exterior_tangent_smooth n h).contDiffAt
  convert (D.sqrt (mul_ne_zero (by norm_num) p.ne')).div_const 4 using 1
  funext q
  exact congrArg (fun x : ℝ => √x/4) (actual_exterior_area_discriminant q h)

private theorem local_exterior_canonical_turn_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    {U V G : NorthLengthVariation→ℝ} (DU : ContDiffAt ℝ n U d) (DV : ContDiffAt ℝ n V d)
    (DG : ContDiffAt ℝ n G d) (hu : 0<U d) (hv : 0<V d) (hg : 0<(G d)^2-U d*V d) :
    ContDiffAt ℝ n (fun p => canonicalGramTurn (U p) (V p) (G p)) d := by
  have hne := gram_cross_nonzero_of_strict_gap hu hv hg
  have ev : ∀ᶠ p in 𝓝 d, normalGramSign (G p)=normalGramSign (G d) := by
    rcases lt_or_gt_of_ne hne with hn | hp
    · filter_upwards [DG.continuousAt.eventually (eventually_lt_nhds hn)] with p hp
      simp [normalGramSign,hn,hp]
    · filter_upwards [DG.continuousAt.eventually (eventually_gt_nhds hp)] with p hp'
      simp [normalGramSign,not_lt_of_gt hp,not_lt_of_gt hp']
  have nr : ContDiffAt ℝ n (fun p => -normalGramSign (G d)*√(G p^2-U p*V p)) d :=
    contDiffAt_const.mul (((DG.pow 2).sub (DU.mul DV)).sqrt hg.ne')
  have dr := (DU.sqrt hu.ne').mul (DV.sqrt hv.ne')
  have q := nr.div dr (mul_ne_zero (Real.sqrt_pos.2 hu).ne' (Real.sqrt_pos.2 hv).ne')
  have a : ContDiff ℝ n Real.arsinh := Real.contDiff_arsinh
  refine (a.contDiffAt.comp d q).congr_of_eventuallyEq ?_
  filter_upwards [ev] with p hp
  simp only [canonicalGramTurn,GramSignedTurn,hp,Function.comp_apply,Pi.div_apply]

theorem actual_exterior_action_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    (D : ExteriorBranchAt d) (charge : ℝ) (anchor : RegisteredOpenHinge→ℝ) :
    ContDiffAt ℝ n (registeredExteriorAction charge anchor) d := by
  have T (h : RegisteredOpenHinge) (c : Bool×Fin 3) (hc : c∈hingeCells h.hinge) :
      ContDiffAt ℝ n (fun d => registeredExteriorLocalTurn d h c) d := by
    obtain ⟨u,v,g⟩ := (D h).2 c hc
    have E := actual_exterior_projected_gram_smooth n d h (D h).1.ne'
    exact local_exterior_canonical_turn_smooth n d (E _ _) (E _ _) (E _ _) u v g
  have row (h : RegisteredOpenHinge) : ContDiffAt ℝ n (fun d => registeredExteriorTurn anchor d h) d :=
    contDiffAt_const.add (ContDiffAt.sum (fun c hc => T h c hc))
  exact contDiffAt_const.mul (ContDiffAt.sum (fun h _ =>
    (actual_exterior_area_smooth n d h (D h).1).mul (row h)))

theorem actual_total_registered_reference_hessian (charge : ℝ) (anchor : RegisteredOpenHinge→ℝ)
    (v : NorthLengthVariation) :
    lengthDirectional (fullPoleGradientWithExterior charge (registeredExteriorAction charge anchor)) 0 v =
      closedReferencePoleRow charge v+
        lengthDirectional (fullPoleAngularResidual charge (registeredExteriorAction charge anchor)) 0 v :=
  actual_reference_hessian_with_exterior charge (registeredExteriorAction charge anchor)
    (actual_exterior_branch_eventually_open.mono (fun d hd => actual_exterior_action_smooth 2 d hd charge anchor)) v

#print axioms actual_rational_exterior_wedge_margins
#print axioms actual_open_and_interior_common_neighborhood
#print axioms actual_total_registered_reference_hessian
end
end SAQG.Causal.FacetTransport
