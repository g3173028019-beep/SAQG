import Causal.ActualAllHeightRefinement

/-! Equality of true perturbed leg data at an arbitrary inserted cut
allows an explicit measured phase *exchange*. The two separately
measured phases need not agree. We retain the corresponding actual
outer phases in the chronological composition. -/
namespace SAQG.Causal.FacetTransport
noncomputable section
set_option maxHeartbeats 950000

private theorem all_height_entrance_phase_cont (x y c : ℝ) (hx : 0<x) (W : x<y) (hc : 0<c)
    (a : RegisteredOpenHinge→ℝ) (b : Bool) :
    Continuous (actualHeightEntrancePhase x y c hx W hc a b) := by
  unfold actualHeightEntrancePhase
  fun_prop

private theorem all_height_exit_phase_cont (x y c : ℝ) (hx : 0<x) (W : x<y) (hc : 0<c)
    (a : RegisteredOpenHinge→ℝ) (b : Bool) :
    Continuous (actualHeightExitPhase x y c hx W hc a b) := by
  unfold actualHeightExitPhase
  fun_prop

def actualHeightDressedUnitary (ħ x y c : ℝ) (hx : 0<x) (W : x<y) (hc : 0<c)
    (a : RegisteredOpenHinge→ℝ) (b : Bool) : Wave ≃ₗᵢ[ℂ] Wave :=
  (boundaryPhaseUnitary ħ (-actualHeightEntrancePhase x y c hx W hc a b)
    (all_height_entrance_phase_cont x y c hx W hc a b).neg).trans
      ((reducedUnitary ħ (actualFiniteHeightStep x y c hx W hc).tau).trans
        (boundaryPhaseUnitary ħ (actualHeightExitPhase x y c hx W hc a b)
          (all_height_exit_phase_cont x y c hx W hc a b)))

def actualHeightInsertedPhaseExchange (ħ x y z c : ℝ) (hx : 0<x) (W : x<y) (V : y<z)
    (hc : 0<c) (a d : RegisteredOpenHinge→ℝ) (b : Bool) : Wave ≃ₗᵢ[ℂ] Wave :=
  boundaryPhaseUnitary ħ
    (actualHeightEntrancePhase y z c (hx.trans W) V hc d (!b)-actualHeightExitPhase x y c hx W hc a b)
    ((all_height_entrance_phase_cont y z c (hx.trans W) V hc d (!b)).sub
      (all_height_exit_phase_cont x y c hx W hc a b))

theorem actual_all_height_dressed_phase_composition (ħ x y z c : ℝ) (hx : 0<x) (W : x<y) (V : y<z)
    (hc : 0<c) (a d : RegisteredOpenHinge→ℝ) (b : Bool) (f : Wave) :
    actualHeightDressedUnitary ħ y z c (hx.trans W) V hc d (!b)
      (actualHeightInsertedPhaseExchange ħ x y z c hx W V hc a d b
        (actualHeightDressedUnitary ħ x y c hx W hc a b f)) =
    boundaryPhaseUnitary ħ (actualHeightExitPhase y z c (hx.trans W) V hc d (!b))
      (all_height_exit_phase_cont y z c (hx.trans W) V hc d (!b))
      (reducedUnitary ħ ((actualFiniteHeightStep y z c (hx.trans W) V hc).tau+
        (actualFiniteHeightStep x y c hx W hc).tau)
        (boundaryPhaseUnitary ħ (-actualHeightEntrancePhase x y c hx W hc a b)
          (all_height_entrance_phase_cont x y c hx W hc a b).neg f)) := by
  let A := actualHeightExitPhase x y c hx W hc a b
  let B := actualHeightEntrancePhase y z c (hx.trans W) V hc d (!b)
  let X := actualHeightEntrancePhase x y c hx W hc a b
  let Y := actualHeightExitPhase y z c (hx.trans W) V hc d (!b)
  let t := (actualFiniteHeightStep x y c hx W hc).tau
  let u := (actualFiniteHeightStep y z c (hx.trans W) V hc).tau
  have cA : Continuous A := all_height_exit_phase_cont x y c hx W hc a b
  have cB : Continuous B := all_height_entrance_phase_cont y z c (hx.trans W) V hc d (!b)
  have cX : Continuous X := all_height_entrance_phase_cont x y c hx W hc a b
  have cY : Continuous Y := all_height_exit_phase_cont y z c (hx.trans W) V hc d (!b)
  let g := reducedUnitary ħ t (boundaryPhaseLp ħ (-X) cX.neg f)
  change boundaryPhaseLp ħ Y cY (reducedUnitary ħ u (boundaryPhaseLp ħ (-B) cB.neg
    (boundaryPhaseLp ħ (B-A) (cB.sub cA) (boundaryPhaseLp ħ A cA g)))) =
    boundaryPhaseLp ħ Y cY (reducedUnitary ħ (u+t) (boundaryPhaseLp ħ (-X) cX.neg f))
  rw [measured_boundary_phase_lp_add ħ (B-A) A (cB.sub cA) cA]
  have E : B-A+A=B := sub_add_cancel B A
  simp only [E]
  have J : boundaryPhaseLp ħ (-B) cB.neg (boundaryPhaseLp ħ B cB g)=g :=
    (boundaryPhaseUnitary ħ B cB).symm_apply_apply g
  rw [J]
  unfold g
  rw [reducedUnitary_semigroup]

/-- At all the actual rigid-shell widths proved admissible, both
quadratic source phases in the exchange truly arise from the action. -/
theorem actual_height_phase_exchange_has_true_actions {x y z c : ℝ}
    (X : 1≤x) (W : x<y) (V : y<z) (Z : z≤3) (hc : 0<c)
    (a d : RegisteredOpenHinge→ℝ) (b : Bool) (p q r : ℝ) :
    let hx : 0<x := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) X
    let hy : 0<y := hx.trans W
    (actualHeightQuadratic x y c a b p q (actualHeightLinearPole x y c p q) =
      actualHeightExitPhase x y c hx W hc a b q-actualHeightEntrancePhase x y c hx W hc a b p+
        (q-p)^2/(2*(actualFiniteHeightStep x y c hx W hc).tau)) ∧
    (actualHeightQuadratic y z c d (!b) q r (actualHeightLinearPole y z c q r) =
      actualHeightExitPhase y z c hy V hc d (!b) r-actualHeightEntrancePhase y z c hy V hc d (!b) q+
        (r-q)^2/(2*(actualFiniteHeightStep y z c hy V hc).tau)) := by
  dsimp only
  exact ⟨actual_height_reduced_quadratic_phase_split _ W hc
    (actual_all_height_exterior_branch X W (V.le.trans Z)) a b p q,
    actual_height_reduced_quadratic_phase_split _ V hc
      (actual_all_height_exterior_branch (X.trans W.le) V Z) d (!b) q r⟩

/-- Strict finite-cut defect on the entire registered physical interval
family. This is instantiated only after the actual measured Schur
identification, and does not assert finite raw insertion equivalence. -/
theorem actual_all_height_source_subdivision_strict {x y z c : ℝ}
    (hx : 0<x) (W : x<y) (V : y<z) (hc : 0<c) :
    (actualFiniteHeightStep x z c hx (W.trans V) hc).tau <
      (actualFiniteHeightStep x y c hx W hc).tau+
      (actualFiniteHeightStep y z c (hx.trans W) V hc).tau := by
  let S := sourceReferenceStep c hc
  let K := 16*S.volume*S.sqrtA/(9*S.charge)
  have hK : 0<K := div_pos (mul_pos (mul_pos (by norm_num) S.volume_pos) S.sqrtA_pos)
    (mul_pos (by norm_num) hc)
  have A : 0<S.a := pow_pos S.sqrtA_pos _
  have T := SAQG.Sixth.CutGluing.raw_insertion_strict (C:=K) (a:=S.a) (E:=S.equator) (Z:=S.poles)
    (x:=x) (b:=y) (y:=z) hK A S.equator_pos S.poles_pos hx W V
  rw [source_step_interval_is_raw_interval (actualFiniteHeightStep x z c hx (W.trans V) hc),
    source_step_interval_is_raw_interval (actualFiniteHeightStep x y c hx W hc),
    source_step_interval_is_raw_interval (actualFiniteHeightStep y z c (hx.trans W) V hc)]
  exact T

#print axioms actual_all_height_dressed_phase_composition
#print axioms actual_height_phase_exchange_has_true_actions
#print axioms actual_all_height_source_subdivision_strict
end
end SAQG.Causal.FacetTransport
