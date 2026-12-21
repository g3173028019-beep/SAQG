import Gravity.Section09ActualCorrectionFixedLayout
import Gravity.Section09ActualCorrectionDirectionalJetPair

/-! Combine the real native coefficient term list into a finite linear
map from prepared-request jets. Its smoothness and its domain refer to
state jets only. This distinction permits actual transverse cutoffs
without cutting off large but admissible target increments. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open MaterialLinearExpression
open SAQG.Sections.Gravity.MaterialSecondJets
variable {H E I : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

/-- A bounded ordered derivative word encoded with zero padding in the
real native directional jet. No permutations of the derivative order. -/
def packOrderedWord : ∀ (r : ℕ) (w : List (Fin 4)), w.length≤r → (Fin r→Fin 5)
  | 0,[],_ => fun i=>Fin.elim0 i
  | 0,_::_,h => False.elim (by simp at h)
  | r+1,[],_ => Fin.cons 0 (packOrderedWord r [] (Nat.zero_le _))
  | r+1,i::w,h => Fin.cons i.succ (packOrderedWord r w (by simpa using h))

theorem original_actual_packed_ordered_word
    (d : Fin 4→H) (f : H→ℝ) (r : ℕ) (w : List (Fin 4)) (h : w.length≤r) :
    (fun q=>actualCorrectionDirectionalJet d r f q (packOrderedWord r w h)) =
      nativeCorrectionOrderedDerivative f (w.map d) := by
  induction r generalizing w with
  | zero =>
    cases w with
    | nil => rfl
    | cons i w => simp at h
  | succ r ih =>
    cases w with
    | nil =>
      simpa only [packOrderedWord,actualCorrectionDirectionalJet,Fin.cons_zero,Fin.cases_zero,
        Fin.tail_cons] using ih [] (Nat.zero_le _)
    | cons i w =>
      funext q
      simp only [packOrderedWord,actualCorrectionDirectionalJet,Fin.cons_zero,Fin.cases_succ,
        Fin.tail_cons,List.map_cons,nativeCorrectionOrderedDerivative,scalarPartial]
      rw [ih w (by simpa using h)]

structure PreparedLinearKernel (E I : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (r : ℕ) where
  stateDomain : Set (CorrectionJet E r)
  openDomain : IsOpen stateDomain
  read : CorrectionJet E r → (CorrectionJet (I→ℝ) r→L[ℝ]ℝ)
  smooth : ContDiffOn ℝ ∞ read stateDomain

namespace FixedCorrectionLayout
def Term.forceProjection (t : Term E I) (r : ℕ) (h : t.word.length≤r) :
    CorrectionJet (I→ℝ) r→L[ℝ]ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I=>ℝ) t.slot).comp
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin r→Fin 5=>I→ℝ) (packOrderedWord r t.word h))

theorem original_term_force_projection_ordered
    (t : Term E I) (r : ℕ) (h : t.word.length≤r)
    (d : Fin 4→H) (u : H→I→ℝ) {O : Set H} (o : IsOpen O)
    (smoothU : ContDiffOn ℝ ∞ u O) (q : H) (hq : q∈O) :
    t.forceProjection r h (actualCorrectionDirectionalJet d r u q)=
      nativeCorrectionOrderedDerivative (fun x=>u x t.slot) (t.word.map d) q := by
  let P := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I=>ℝ) t.slot
  have J := original_actual_directional_jet_map d u P r o smoothU hq
  have E := congrFun J (packOrderedWord r t.word h)
  exact E.symm.trans (congrFun (original_actual_packed_ordered_word d (P ∘ u) r t.word h) q)

def Term.linearKernel (t : Term E I) (r : ℕ) (s : t.r≤r) (w : t.word.length≤r) :
    PreparedLinearKernel E I r :=
  let c := t.coeff.liftTo r s
  ⟨c.domain,c.open_domain,fun x=>c.read x • t.forceProjection r w,c.smooth.smul contDiffOn_const⟩

def linearTable (r : ℕ) : ∀ (terms : List (Term E I)),
    (∀ t∈terms,t.r≤r ∧ t.word.length≤r) → PreparedLinearKernel E I r
  | [],_ => ⟨univ,isOpen_univ,fun _=>0,contDiffOn_const⟩
  | t::ts,h =>
    let a := t.linearKernel r (h t (List.mem_cons_self ..)).1 (h t (List.mem_cons_self ..)).2
    let b := linearTable r ts (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    ⟨a.stateDomain∩b.stateDomain,a.openDomain.inter b.openDomain,
      fun x=>a.read x+b.read x,(a.smooth.mono inter_subset_left).add (b.smooth.mono inter_subset_right)⟩

theorem original_linear_table_exact
    (r : ℕ) (d : Fin 4→H) (X : H→E) (u : H→I→ℝ) {O : Set H}
    (o : IsOpen O) (smoothU : ContDiffOn ℝ ∞ u O)
    {terms : List (Term E I)} {raw : List (NativeCorrectionTerm H I)}
    (m : List.Forall₂ (Term.Matches d X O) terms raw)
    (bound : ∀ t∈terms,t.r≤r ∧ t.word.length≤r) :
    let G := linearTable r terms bound
    MapsTo (actualCorrectionDirectionalJet d r X) O G.stateDomain ∧
    ∀ q∈O,G.read (actualCorrectionDirectionalJet d r X q) (actualCorrectionDirectionalJet d r u q)=
      nativeCorrectionTermSum (fun i x=>u x i) raw q := by
  induction m with
  | nil => exact ⟨fun _ _=>mem_univ _,fun _ _=>rfl⟩
  | @cons a b as bs hab htail ih =>
    have A := bound a (List.mem_cons_self ..)
    have ihR := ih (fun t ht=>bound t (List.mem_cons_of_mem _ ht))
    have K := (a.coeff.liftTo_registers hab.2.2 r A.1)
    refine ⟨fun q hq=>⟨K.1 hq,ihR.1 hq⟩,?_⟩
    intro q hq
    have F := original_term_force_projection_ordered a r A.2 d u o smoothU q hq
    change (a.coeff.liftTo r A.1).read (actualCorrectionDirectionalJet d r X q) *
      a.forceProjection r A.2 (actualCorrectionDirectionalJet d r u q) +
      (linearTable r as (fun t ht=>bound t (List.mem_cons_of_mem _ ht))).read
        (actualCorrectionDirectionalJet d r X q) (actualCorrectionDirectionalJet d r u q) =
      b.coeff q*nativeCorrectionOrderedDerivative (fun x=>u x b.slot) b.word q +
        nativeCorrectionTermSum (fun i x=>u x i) bs q
    have C : b.coeff q = (a.coeff.liftTo r A.1).read (actualCorrectionDirectionalJet d r X q) := K.2 hq
    rw [←C,F,hab.1,hab.2.1,ihR.2 q hq]

theorem original_fixed_layout_actual_linear_jet_table
    (L : FixedCorrectionLayout E I) {A : MaterialLinearExpression H I}
    (r : ℕ) (d : Fin 4→H) (X : H→E) (u : H→I→ℝ) {O : Set H}
    (o : IsOpen O) (sx : ContDiffOn ℝ ∞ X O) (su : ContDiffOn ℝ ∞ u O)
    (same : L.Matches d X O A) (coeffs : SmoothCoefficients O A)
    (bound : ∀ t∈L.terms,t.r≤r ∧ t.word.length≤r) :
    let G := linearTable r L.terms bound
    MapsTo (actualCorrectionDirectionalJet d r X) O G.stateDomain ∧
    ∀ q∈O,G.read (actualCorrectionDirectionalJet d r X q) (actualCorrectionDirectionalJet d r u q)=
      eval (fun i x=>u x i) A q := by
  have m := original_fixed_layout_reads_expanded_source d X o sx same
  have R := original_linear_table_exact r d X u o su m bound
  refine ⟨R.1,fun q hq=>(R.2 q hq).trans ?_⟩
  exact (original_correction_expansion_exact (fun i x=>u x i) A o
    (fun j=>contDiffOn_pi.mp su j) coeffs hq).symm

#print axioms original_fixed_layout_actual_linear_jet_table
end FixedCorrectionLayout
end SAQG.Sections.Gravity.MaterialGramConnection

