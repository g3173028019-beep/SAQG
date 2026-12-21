import Causal.Section12PerturbedStars
import Causal.Section12TiltedBoundaryJet
/-! The actual frozen-shell inner-star first variations vanish for both
gauges and physical Q on each strict, correctly oriented tilted step. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 500000
private theorem closed_cone_jet_of_sq_paths
    (f g : ℝ→TentVertex→TentVertex→ℝ) (H : ∀ i j, MiddleFirstJet (fun t => f t i j) (fun t => g t i j))
    (i j r s : TentVertex) (N : hingeGramDet (apexGram (g 0) .old) i j≠0) :
    MiddleFirstJet (fun t => coneProjection (apexGram (f t) .old) i j r s)
      (fun t => coneProjection (apexGram (g t) .old) i j r s) := by
  have P (u v : TentVertex) : MiddleFirstJet (fun t => apexGram (f t) .old u v)
      (fun t => apexGram (g t) .old u v) := ((H .old u).add (H .old v)).sub (H u v) |>.div
          (MiddleFirstJet.const 2) (by norm_num)
  have D := ((P i i).mul (P j j)).sub ((P i j).mul (P i j))
  have N' : apexGram (g 0) .old i i*apexGram (g 0) .old j j-
      apexGram (g 0) .old i j*apexGram (g 0) .old i j≠0 := by
    simpa only [hingeGramDet,pow_two] using N
  have A := ((P j j).mul (P r i)).mul (P i s)
  have B := (P i j).mul (((P r i).mul (P j s)).add ((P r j).mul (P i s)))
  have C := ((P i i).mul (P r j)).mul (P j s)
  simpa only [coneProjection,hingeGramDet,pow_two] using
    (P r s).sub (((A.sub B).add C).div D N')

namespace TiltStep
def frozenStarTurn (D : TiltStep) (c r s : Link) (t : ℝ) : ℝ :=
  let P := registeredStarGram (D.frozen t) c
  canonicalGramTurn (P r r) (P s s) (P r s)

private theorem frozen_base_pole_positive (D : TiltStep) (C : ClosedBranchAt D.table) :
    0<referenceVaried (D.frozen 0) .old .new := by
  simpa only [frozen,north_line_zero] using C.1.1

private theorem frozen_polar_hinge_positive (D : TiltStep) (C : ClosedBranchAt D.table) (h : ClosedHingeIndex) :
    0<registeredPoleGram (D.frozen 0) (closedLink h) (closedLink h) := by
  simpa only [frozen,north_line_zero] using closed_hinge_denominator_positive _ C h

theorem closed_turn_ambient_to_frozen_jet (D : TiltStep) (C : ClosedBranchAt D.table)
    (h : ClosedHingeIndex) (r s : Link)
    (U : 0<registeredStarGram (D.table) (closedLink h) r r)
    (V : 0<registeredStarGram (D.table) (closedLink h) s s)
    (G : 0<(registeredStarGram (D.table) (closedLink h) r s)^2-
       registeredStarGram (D.table) (closedLink h) r r*
         registeredStarGram (D.table) (closedLink h) s s)
    (B : ExteriorBranchAt D.table) :
    MiddleFirstJet (D.turn (closedLink h) r s) (D.frozenStarTurn (closedLink h) r s) := by
  let c := closedLink h
  let f := D.sq
  let g := fun t => referenceVaried (D.frozen t)
  let d := D.table
  have hf (i j : TentVertex) : MiddleFirstJet (fun t => f t i j) (fun t => g t i j) :=
    D.frozen_jet i j
  have F : g 0=referenceVaried d := by simp only [g,frozen,north_line_zero,d]
  have Q0 : hingeGramDet (apexGram (g 0) .old) .new (.shell c)≠0 := by
    let s : Bool×Fin 3 := (true,0)
    have T : 0<registeredLocalTangentDet d (.inl h) s :=
      registered_local_tangent_strict d (.inl h) s C B
    rw [registeredLocalTangentDet,
      local_tangent_det_scalar _ (registered_local_hinge_gram_is_symmetric d _ s)] at T
    rw [F]
    cases h <;> exact T.ne'
  have Bp := D.frozen_base_pole_positive C
  have Bh := D.frozen_polar_hinge_positive C h
  have Cp : Continuous (D.frozen) := (north_line_smooth 1 _ _).continuous
  have pv : ∀ᶠ t in 𝓝 (0:ℝ), (g t) .old .new≠0 :=
    ((varied_squared_length_continuous .old .new).comp Cp).continuousAt.eventually_ne Bp.ne'
  have ph : ∀ᶠ t in 𝓝 (0:ℝ), registeredPoleGram (D.frozen t) c c≠0 := by
    have E := (registered_pole_gram_smooth 1 (D.frozen 0) Bp.ne' c c).continuousAt.comp Cp.continuousAt
    exact E.eventually_ne Bh.ne'
  let K (i j : Link) := fun t => coneProjection (apexGram (g t) .old) .new (.shell c) (.shell i) (.shell j)
  have M (i j : Link) : (fun t => registeredStarGram (D.frozen t) c i j)=ᶠ[𝓝 0] K i j := by
    filter_upwards [pv,ph] with t p q
    exact two_hinge_projections_agree _ _ _ _ p q
  have H (i j : Link) : MiddleFirstJet (D.proj c i j) (K i j) := by
    have J := closed_cone_jet_of_sq_paths f g hf .new (.shell c) (.shell i) (.shell j) Q0
    simpa only [f,K,D.cone_projection_of_actual_flat_sq] using J
  have I (i j : Link) : K i j 0=registeredStarGram d c i j := by
    simpa only [frozen,north_line_zero,d] using (M i j).self_of_nhds.symm
  have J := anySignedGramJet (H r r) (H s s) (H r s)
    (by rwa [I r r]) (by rwa [I s s]) (by rwa [I r s,I r r,I s s])
  obtain ⟨J0,k,J₁,J₂⟩ := J
  have E : D.frozenStarTurn c r s=ᶠ[𝓝 0]
      fun t => canonicalGramTurn (K r r t) (K s s t) (K r s t) := by
    filter_upwards [M r r,M s s,M r s] with t A B C
    unfold frozenStarTurn
    dsimp only
    rw [A,B,C]
  refine ⟨J0.trans E.self_of_nhds.symm,k,?_,J₂.congr_of_eventuallyEq E⟩
  have FTurn : D.turn c r s =
      (fun t => canonicalGramTurn (D.proj c r r t) (D.proj c s s t) (D.proj c r s t)) := rfl
  change HasDerivAt (D.turn c r s) k 0
  exact FTurn.symm ▸ J₁

theorem frozen_polar_defect_jet_zero (D : TiltStep) (C : ClosedBranchAt D.table)
    (B : ExteriorBranchAt D.table) (b : Bool) (S : D.polarOriented b 0) :
    HasDerivAt (fun t => polarDefect (D.frozen t) b) 0 0 := by
  let c := starPole b
  have J (k : Fin 3) : MiddleFirstJet (D.turn c (polarIn k) (polarOut k))
      (fun t => polarTurn (D.frozen t) b k) := by
    obtain ⟨U,V,G⟩ := (C.2 b).2 k
    exact D.closed_turn_ambient_to_frozen_jet C (.inl b) _ _ U V G B
  obtain ⟨_,s,A₁,A₂⟩ := ((J 0).add (J 1)).add (J 2)
  have E : (fun t => (D.turn c (polarIn 0) (polarOut 0) t+D.turn c (polarIn 1) (polarOut 1) t)+
      D.turn c (polarIn 2) (polarOut 2) t)=ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [D.polar_closed_angles_near C B b S] with t H
    change D.turn c (northEquator 1) (northEquator 2) t+
      D.turn c (northEquator 2) (northEquator 0) t+D.turn c (northEquator 0) (northEquator 1) t=0
    linarith
  have Z : s=0 := A₁.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq E)
  rw [Z] at A₂
  exact A₂

theorem frozen_equatorial_defect_jet_zero (D : TiltStep) (C : ClosedBranchAt D.table)
    (B : ExteriorBranchAt D.table) (h : Fin 3) (S : D.eqOriented h 0) :
    HasDerivAt (fun t => eqDefect (D.frozen t) h) 0 0 := by
  let c := northEquator h
  have J (x y : Bool) : MiddleFirstJet (D.turn c (otherEquator h x) (starPole y))
      (fun t => eqTurn (D.frozen t) h x y) := by
    obtain ⟨U,V,G⟩ := (C.1.2 h).2 x y
    exact D.closed_turn_ambient_to_frozen_jet C (.inr h) _ _ U V G B
  obtain ⟨_,s,A₁,A₂⟩ := ((J false false).add (J false true)).add ((J true false).add (J true true))
  have E : (fun t => (D.turn c (otherEquator h false) (starPole false) t+
      D.turn c (otherEquator h false) (starPole true) t)+
      (D.turn c (otherEquator h true) (starPole false) t+
      D.turn c (otherEquator h true) (starPole true) t))=ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [D.equatorial_closed_angles_near C B h S] with t H
    linarith
  have Z : s=0 := A₁.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq E)
  rw [Z] at A₂
  exact A₂

theorem frozen_all_five_closed_defect_jets_zero (D : TiltStep)
    (C : ClosedBranchAt D.table) (B : ExteriorBranchAt D.table) (P : ∀ b,D.polarOriented b 0) (E : ∀ h,D.eqOriented h 0) (h : ClosedHingeIndex) :
    HasDerivAt (fun t => closedDefect (D.frozen t) h) 0 0 := by
  cases h with
  | inl b => exact D.frozen_polar_defect_jet_zero C B b (P b)
  | inr k => exact D.frozen_equatorial_defect_jet_zero C B k (E k)

end TiltStep
#print axioms TiltStep.closed_turn_ambient_to_frozen_jet
#print axioms TiltStep.frozen_all_five_closed_defect_jets_zero
end
end SAQG.Causal.FacetTransport
