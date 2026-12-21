import Gravity.Section09HamiltonDirectForwardAtlas
import Gravity.Section09HamiltonDirectPackedRead
import Gravity.Section09HamiltonCompactObservations

/-! The actual two sampled packed forward jets have joint compact-open
continuity. One shrinking of an open base neighborhood supplies all
finite compact active coefficient ranges for the supported extension. -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace SAQG.Sections.Gravity.Hamilton09

variable {I E A : Type*} [Fintype I] [Fintype A]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]

theorem original_actual_first_jet_joint_continuous (S : RealTorusCinf I E) :
    Continuous (fun z : E×TorusCover=>actualFirstJet (S.read z.1) z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let K := closedBall a.2 1
  have k : IsCompact K := isCompact_closedBall _ _
  let : CompactSpace K := isCompact_iff_compactSpace.mp k
  let W : Set (E×TorusCover) := univ×ˢ K
  have C (n : ℕ) : Continuous (fun z : W=>
      S.jetOnCompact n K z.1.1 ⟨z.1.2,z.2.2⟩) :=
    continuous_eval.comp
      (((S.continuous_jetOnCompact n K k).comp (continuous_fst.comp continuous_subtypeVal)).prodMk
        ((continuous_snd.comp continuous_subtypeVal).subtype_mk _))
  have T : Continuous (fun z : W=>actualFirstJet (S.read z.1.1) z.1.2) := by
    apply continuous_pi
    rintro ⟨r,i⟩
    cases r with
    | none =>
      let v : Fin 0→TorusCover := fun j=>Fin.elim0 j
      have Z : Continuous (fun z : W=>iteratedFDeriv ℝ 0 (S.read z.1.1) z.1.2 v i) :=
        (continuous_apply i).comp ((continuous_eval_const v).comp (C 0))
      simpa only [actualFirstJet,iteratedFDeriv_zero_apply] using Z
    | some j =>
      let v : Fin 1→TorusCover := fun _=>coverAxis j
      have Z : Continuous (fun z : W=>iteratedFDeriv ℝ 1 (S.read z.1.1) z.1.2 v i) :=
        (continuous_apply i).comp ((continuous_eval_const v).comp (C 1))
      simpa only [actualFirstJet,iteratedFDeriv_one_apply,v] using Z
  have O : ContinuousOn (fun z : E×TorusCover=>actualFirstJet (S.read z.1) z.2) W :=
    continuousOn_iff_continuous_domRestrict.mpr T
  exact (O a ⟨mem_univ _,mem_closedBall_self zero_le_one⟩).continuousAt
    (prod_mem_nhds (univ_mem' fun _=>mem_univ _) (closedBall_mem_nhds _ zero_lt_one))

def actualForwardParameter (f : PackedForwardField) (x : TorusCover) : ForwardJetPair×TorusCover :=
  ((actualFirstJet f x,actualFirstJet f (packedNativeAxialCover f x)),x)

theorem original_actual_packed_forward_parameter_continuous (S : RealTorusCinf PackedSectionSlot E) :
    Continuous (fun z : E×TorusCover=>actualForwardParameter (S.read z.1) z.2) := by
  have J := original_actual_first_jet_joint_continuous S
  have P : Continuous (fun z : E×TorusCover=>(packedFirstValue (actualFirstJet (S.read z.1) z.2))) :=
    (continuous_pi (fun j=>continuous_apply (none,j))).comp J
  have M : Continuous (fun z : E×TorusCover=>packedNativeAxialCover (S.read z.1) z.2) :=
    continuous_snd.add (packedForwardAxisRead.toContinuousLinearMap.continuous.comp P)
  exact (J.prodMk (J.comp (continuous_fst.prodMk M))).prodMk continuous_snd

theorem original_direct_forward_one_compact_parameter_window
    (S : RealTorusCinf PackedSectionSlot E) (ref : E)
    (K : A→Set TorusCover) (kc : ∀ i,IsCompact (K i))
    (G : A→Set (ForwardJetPair×TorusCover)) (gOpen : ∀ i,IsOpen (G i))
    (gRef : ∀ i,MapsTo (actualForwardParameter (S.read ref)) (K i) (G i))
    {U : Set E} (uOpen : IsOpen U) (inU : ref∈U) :
    ∃ V : Set E,∃ C : A→Set (ForwardJetPair×TorusCover),
      IsOpen V ∧ ref∈V ∧ V⊆U ∧ (∀ i,IsCompact (C i) ∧ C i⊆G i) ∧
      ∀ a∈V,∀ i,MapsTo (actualForwardParameter (S.read a)) (K i) (C i) := by
  have J := original_actual_packed_forward_parameter_continuous S
  have ex (i : A) : ∃ C,IsCompact C ∧ (actualForwardParameter (S.read ref) '' K i)⊆interior C ∧ C⊆G i := by
    have f : Continuous (actualForwardParameter (S.read ref)) := J.comp
      ((continuous_const (y:=ref)).prodMk continuous_id)
    have k := (kc i).image f
    exact exists_compact_between k (gOpen i) (gRef i).image_subset
  choose C Ck refC inG using ex
  let O (i : A) : Set E := {u | MapsTo (actualForwardParameter (S.read u)) (K i) (interior (C i))}
  have Oo (i : A) : IsOpen (O i) := by
    let R (u : E) : C(K i,ForwardJetPair×TorusCover) :=
      ⟨fun x=>actualForwardParameter (S.read u) x,J.comp ((continuous_const (y:=u)).prodMk continuous_subtypeVal)⟩
    have r : Continuous R := ContinuousMap.continuous_of_continuous_uncurry R
      (J.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
    let : CompactSpace (K i) := isCompact_iff_compactSpace.mp (kc i)
    have h := ContinuousMap.isOpen_setOfPred_mapsTo
      (isCompact_univ : IsCompact (univ : Set (K i))) (isOpen_interior (s:=C i))
    have eq : O i=R⁻¹' {f | MapsTo f univ (interior (C i))} := by
      ext b
      exact ⟨fun v x _=>v x.2,fun v x hx=>v (x:=⟨x,hx⟩) (mem_univ _)⟩
    rw [eq]
    exact h.preimage r
  have refO (i : A) : ref∈O i := fun x hx=>refC i ⟨x,hx,rfl⟩
  exact ⟨U ∩ ⋂ i,O i,C,uOpen.inter (isOpen_iInter_of_finite Oo),
    ⟨inU,mem_iInter.mpr refO⟩,inter_subset_left,fun i=>⟨Ck i,inG i⟩,
    fun a ha i x hx=>interior_subset ((mem_iInter.mp ha.2 i) hx)⟩

#print axioms original_actual_first_jet_joint_continuous
#print axioms original_actual_packed_forward_parameter_continuous
#print axioms original_direct_forward_one_compact_parameter_window
end SAQG.Sections.Gravity.Hamilton09
