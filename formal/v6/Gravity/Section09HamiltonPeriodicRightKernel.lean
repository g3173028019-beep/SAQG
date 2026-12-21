import Gravity.Section09HamiltonActualJetRanges
import Gravity.Section09HamiltonSupportedKernel
import Gravity.Section09HamiltonPackedDonorMoved

/-! Periodize a true fixed-site correction kernel. Its compact cutoff
depends only on site and current physical state jets. The prepared
advance/forcing jets remain linear and completely unrestricted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Filter Metric
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.Smooth9.RingMask

section Translation
variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem original_periodic_actual_directional_jet
    (d : Fin 4→H) (v : H) (f : H→E) (deck : ∀ x,f (x+v)=f x)
    (n : ℕ) (x : H) :
    actualCorrectionDirectionalJet d n f (x+v)=actualCorrectionDirectionalJet d n f x := by
  induction n generalizing x with
  | zero => funext j; exact deck x
  | succ n ih =>
    funext j
    cases hj : j 0 using Fin.cases with
    | zero => simpa only [actualCorrectionDirectionalJet,hj,Fin.cases_zero]
        using congrFun (ih x) (Fin.tail j)
    | succ i =>
      let g := fun y => actualCorrectionDirectionalJet d n f y (Fin.tail j)
      have eq : (fun y=>g (y+v))=g := funext (fun y=>congrFun (ih y) (Fin.tail j))
      have D := fderiv_comp_add_right (𝕜:=ℝ) (f:=g) (x:=x) v
      rw [eq] at D
      simpa only [actualCorrectionDirectionalJet,hj,Fin.cases_succ]
        using congrArg (fun A : H→L[ℝ]E=>A (d i)) D.symm

end Translation

section Cutoff
variable {E Q Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The whole multiplier lives on finite native state/site coordinates.
Taking a limit or imposing a bound on the forcing would not prove this. -/
theorem original_fixed_state_site_cutoff_for_linear_kernel
    (G : E×TorusCover→Q→L[ℝ]Y) (O K : Set (E×TorusCover))
    (o : IsOpen O) (k : IsCompact K) (c : TorusCover) (ρ : ℝ)
    (inside : K ⊆ O ∩ Prod.snd ⁻¹' ball c ρ)
    (sm : ContDiffOn ℝ ∞ G O) :
    ∃ b : E×TorusCover→ℝ, ContDiff ℝ ∞ b ∧
      (∀ z∈K,b z=1) ∧ tsupport b ⊆ O ∩ Prod.snd ⁻¹' ball c ρ ∧
      ContDiff ℝ ∞ (fun z=>b z • G z) ∧
      (∀ a x,x∉closedBall c ρ → b (a,x) • G (a,x)=0) := by
  let U := O ∩ Prod.snd ⁻¹' ball c ρ
  have uo : IsOpen U := o.inter (isOpen_ball.preimage continuous_snd)
  let : FiniteDimensional ℝ TorusCover := by infer_instance
  let : ProperSpace (E×TorusCover) := FiniteDimensional.proper_real _
  let : LocallyCompactSpace (E×TorusCover) := locallyCompact_of_proper
  obtain ⟨K',kc,kIn,kSub⟩ := exists_compact_between k uo inside
  obtain ⟨b,bsm,_,bSupport,bOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n:=(⊤ : ℕ∞)) isOpen_interior k.isClosed kIn
  have bU : tsupport b⊆U := by
    rw [tsupport,bSupport]
    exact (closure_minimal interior_subset kc.isClosed).trans kSub
  have B : tsupport b⊆O := bU.trans inter_subset_left
  refine ⟨b,bsm,fun z hz=>(bOne z).mp hz,bU,
    original_supported_finite_kernel_smooth O o G sm b bsm B,?_⟩
  intro a x xOut
  have bzero : b (a,x)=0 := Function.notMem_support.mp (fun hx=>
    xOut (ball_subset_closedBall (bU (subset_tsupport _ hx)).2))
  rw [bzero,zero_smul]

end Cutoff

section Packed
variable {I J A B E Q : Type*} [Fintype I] [Fintype J]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup B] [Module ℝ B] [UniformSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- A prepared state splits as finite state coordinates and independently
linear request coordinates. Pack the exact localized periodic law into
the real section carrier and construct the standard finite-jet input.
On a registered representative the law is the literal native kernel;
outside the allowed site translates it vanishes. -/
theorem original_prepared_periodic_right_finite_jet_kernel
    (S : RealTorusCinf I A) (T : RealTorusCinf J B)
    (U : Set A) (u : IsOpen U) (n : ℕ)
    (state : CorrectionJet (I→ℝ) n→L[ℝ]E) (force : CorrectionJet (I→ℝ) n→L[ℝ]Q)
    (G : E×TorusCover→Q→L[ℝ](J→ℝ)) (O K : Set (E×TorusCover))
    (o : IsOpen O) (k : IsCompact K) (c : TorusCover) (ρ : ℝ) (small : ρ<1/2)
    (inside : K ⊆ O ∩ Prod.snd ⁻¹' ball c ρ) (sm : ContDiffOn ℝ ∞ G O) :
    ∃ law : A→B, Nonempty (RightFiniteJetCoefficient S T n U law) ∧
      (∀ a x j,
        let v := actualCorrectionDirectionalJet coverAxis n (S.read a) x
        (state v,x-latticeVector j)∈K →
        T.read (law a) x=G (state v,x-latticeVector j) (force v)) ∧
      (∀ a x,x∉translates c ρ→T.read (law a) x=0) ∧
      (∀ a x,force (actualCorrectionDirectionalJet coverAxis n (S.read a) x)=0 →
         T.read (law a) x=0) := by
  obtain ⟨cut,_,cutOne,_,Fsm,Fzero⟩ :=
    original_fixed_state_site_cutoff_for_linear_kernel G O K o k c ρ inside sm
  let F : E×TorusCover→Q→L[ℝ](J→ℝ) := fun z=>cut z • G z
  let P : TorusCover×CorrectionJet (I→ℝ) n→J→ℝ :=
    fun z=>periodize F (state z.2,z.1) (force z.2)
  have ps : ContDiff ℝ ∞ P :=
    ((periodize_smooth F c ρ Fsm Fzero).comp
      ((state.contDiff.comp contDiff_snd).prodMk contDiff_fst)).clm_apply
      (force.contDiff.comp contDiff_snd)
  have pd (x : TorusCover) (j : Lattice) (v : CorrectionJet (I→ℝ) n) :
      P (x+torusLattice j,v)=P (x,v) :=
    congrArg (fun g : Q→L[ℝ](J→ℝ)=>g (force v)) (periodize_periodic F j (state v) x)
  let jet := fun a : A=>actualCorrectionDirectionalJet coverAxis n (S.read a)
  have smooth (a : A) : ContDiff ℝ ∞ (fun x=>P (x,jet a x)) :=
    ps.comp (contDiff_id.prodMk (contDiffOn_univ.mp
      (original_actual_directional_jet_smooth coverAxis (S.read a) n isOpen_univ (S.smooth a).contDiffOn)))
  have deck (a : A) (x : TorusCover) (j : Lattice) :
      P (x+torusLattice j,jet a (x+torusLattice j))=P (x,jet a x) := by
    rw [show jet a (x+torusLattice j)=jet a x from original_periodic_actual_directional_jet
      coverAxis (torusLattice j) (S.read a) (fun y=>S.periodic a y j) n x]
    exact pd x j (jet a x)
  let law := fun a=>T.pack (fun x=>P (x,jet a x)) (smooth a) (deck a)
  have R (a : A) (x : TorusCover) : T.read (law a) x=P (x,jet a x) :=
    congrFun (T.read_pack _ _ _) x
  have C : RightFiniteJetCoefficient S T n U law := {
    coeff := P
    domain := univ
    openDomain := isOpen_univ
    smoothCoeff := ps.contDiffOn
    deckDomain := fun _ _ _=>Iff.rfl
    deckCoeff := fun j x v _=>pd x j v
    actualDomain := fun _ _ _=>mem_univ _
    localRange := fun a ha=>S.actual_finite_jet_local_compact_range coverAxis n unitCell
      isCompact_Icc U u univ isOpen_univ a ha (fun _ _=>mem_univ _)
    formula := fun a _ x=>R a x }
  refine ⟨law,⟨C⟩,?_,?_,?_⟩
  · intro a x j
    dsimp only
    intro h
    have hk : (state (jet a x),x-latticeVector j)∈K := h
    have site : x-latticeVector j∈closedBall c ρ := ball_subset_closedBall (inside hk).2
    rw [R]
    change periodize F (state (jet a x),x) (force (jet a x)) = _
    rw [periodize_chart_readback F small Fzero _ _ j site]
    change ((cut (state (jet a x),x-latticeVector j)) •
      G (state (jet a x),x-latticeVector j)) (force (jet a x))=_
    rw [cutOne _ hk,one_smul]
  · intro a x hx
    rw [R]
    change periodize F (state (jet a x),x) (force (jet a x))=0
    rw [periodize_zero_exterior F c ρ Fzero _ _ hx]
    rfl
  · intro a x hz
    rw [R]
    change periodize F (state (jet a x),x) (force (jet a x))=0
    change force (jet a x)=0 at hz
    rw [hz,map_zero]

end Packed

#print axioms original_periodic_actual_directional_jet
#print axioms original_fixed_state_site_cutoff_for_linear_kernel
#print axioms original_prepared_periodic_right_finite_jet_kernel
end SAQG.Sections.Gravity.Hamilton09
