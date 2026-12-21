import Gravity.Section09HamiltonTameRightInverse
import Gravity.Section09HamiltonPeriodicPack
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! The forward operator first reads the actual periodic section jets, and
then samples the whole native first jet at the actual advanced point.
No unwrapped angular coordinate is treated as a periodic section. -/
noncomputable section
open Set Filter Function
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace SAQG.Sections.Gravity.Hamilton09

variable {I J : Type*} [Fintype I] [Fintype J]
variable {E A Q : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup Q] [Module ℝ Q] [UniformSpace Q]

theorem periodicFirstJet_smooth (f : TorusCover→I→ℝ) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (actualFirstJet f) := by
  apply contDiff_pi.mpr
  rintro ⟨k,i⟩
  cases k with
  | none => exact contDiff_pi.mp h i
  | some k =>
    exact contDiff_pi.mp ((h.fderiv_right (by simp)).clm_apply contDiff_const) i

theorem periodicFirstJet_deck (f : TorusCover→I→ℝ)
    (h : ∀ x k,f (x+torusLattice k)=f x) (x : TorusCover) (k : Fin 4→ℤ) :
    actualFirstJet f (x+torusLattice k)=actualFirstJet f x := by
  have deck : (fun z => f (z+torusLattice k))=f := funext fun z=>h z k
  have df : fderiv ℝ f (x+torusLattice k)=fderiv ℝ f x := by
    rw [←fderiv_comp_add_right,deck]
  funext s
  rcases s with ⟨l,j⟩
  cases l with
  | none => exact congrFun (h x k) j
  | some a => exact congrFun (congrArg (fun L : TorusCover→L[ℝ](I→ℝ)=>L (coverAxis a)) df) j

def periodicFirstJetOf (S : RealTorusCinf I E) (T : RealTorusCinf (JetSlot I) Q) (z : E) : Q :=
  T.pack (actualFirstJet (S.read z))
    (periodicFirstJet_smooth _ (S.smooth z)) (periodicFirstJet_deck _ (S.periodic z))

theorem periodicFirstJetOf_exact (S : RealTorusCinf I E) (T : RealTorusCinf (JetSlot I) Q) (z : E) :
    T.read (periodicFirstJetOf S T z) = actualFirstJet (S.read z) :=
  T.read_pack _ _ _

def periodicLinearRouteOf (S : RealTorusCinf I E) (T : RealTorusCinf J A)
    (L : (I→ℝ)→ₗ[ℝ](J→ℝ)) (z : E) : A :=
  T.pack (fun x=>L (S.read z x))
    (L.toContinuousLinearMap.contDiff.comp (S.smooth z))
    (fun x k=>congrArg L (S.periodic z x k))

theorem periodicLinearRouteOf_exact (S : RealTorusCinf I E) (T : RealTorusCinf J A)
    (L : (I→ℝ)→ₗ[ℝ](J→ℝ)) (z : E) :
    T.read (periodicLinearRouteOf S T L z) = fun x=>L (S.read z x) :=
  T.read_pack _ _ _

def periodicAdvanceOf (T : RealTorusCinf (JetSlot I) Q) (A₀ : RealTorusCinf (Fin 4) A)
    (z : Q×A) : Q :=
  T.pack (fun x=>T.read z.1 (actualDeckAdvance A₀ z.2 x))
    ((T.smooth z.1).comp (contDiff_id.add (A₀.smooth z.2)))
    (fun x k=>by rw [original_actual_deck_advance_equivariant,T.periodic])

theorem periodicAdvanceOf_exact (T : RealTorusCinf (JetSlot I) Q) (A₀ : RealTorusCinf (Fin 4) A)
    (z : Q×A) : T.read (periodicAdvanceOf T A₀ z) =
      fun x=>T.read z.1 (actualDeckAdvance A₀ z.2 x) :=
  T.read_pack _ _ _

/-- Standard fixed linear first-order differential operator theorem
on a compact smooth base (Hamilton, II.2); has loss one. The gate does
not depend on SAQG, native coordinates, cutoffs, or regular geometry. -/
def StandardPeriodicFirstJet (S : RealTorusCinf I E) (T : RealTorusCinf (JetSlot I) Q) : Prop :=
  ∀ (f : E→Q), (∀ a, T.read (f a)=actualFirstJet (S.read a)) →
    SmoothTameOn S.grade T.grade univ f

def preparedActualForwardJets (S : RealTorusCinf I E) (T : RealTorusCinf (JetSlot I) Q)
    (A₀ : RealTorusCinf (Fin 4) A) (axial : (I→ℝ)→ₗ[ℝ](Fin 4→ℝ)) (z : E) : Q×Q :=
  (periodicFirstJetOf S T z,
    periodicAdvanceOf T A₀ (periodicFirstJetOf S T z,periodicLinearRouteOf S A₀ axial z))

theorem original_prepared_periodic_forward_uses_both_actual_jets
    (S : RealTorusCinf I E) (T : RealTorusCinf (JetSlot I) Q)
    (A₀ : RealTorusCinf (Fin 4) A) (axial : (I→ℝ)→ₗ[ℝ](Fin 4→ℝ)) (z : E) (x : TorusCover) :
    T.read (preparedActualForwardJets S T A₀ axial z).1 x = actualFirstJet (S.read z) x ∧
    T.read (preparedActualForwardJets S T A₀ axial z).2 x =
      actualFirstJet (S.read z) (x+axial (S.read z x)) := by
  constructor
  · rw [preparedActualForwardJets,periodicFirstJetOf_exact]
  · rw [preparedActualForwardJets,periodicAdvanceOf_exact]
    simp only [periodicFirstJetOf_exact,actualDeckAdvance,periodicLinearRouteOf_exact]

theorem original_prepared_periodic_forward_jets_tame
    (S : RealTorusCinf I E) (T : RealTorusCinf (JetSlot I) Q)
    (A₀ : RealTorusCinf (Fin 4) A) (axial : (I→ℝ)→ₗ[ℝ](Fin 4→ℝ))
    (jet : StandardPeriodicFirstJet S T) (line : StandardLinearTorusRoute S A₀)
    (comp : StandardDeckComposition T A₀)
    (pair : StandardTamePair S.grade T.grade A₀.grade)
    (chain : StandardTameChain S.grade (productGrade T.grade A₀.grade) T.grade)
    (finish : StandardTamePair S.grade T.grade T.grade) :
    SmoothTameOn S.grade (productGrade T.grade T.grade) univ
      (preparedActualForwardJets S T A₀ axial) := by
  let j := periodicFirstJetOf S T
  let a := periodicLinearRouteOf S A₀ axial
  let m := periodicAdvanceOf T A₀
  have jT := jet j (fun z=>periodicFirstJetOf_exact S T z)
  have aT := line univ a axial isOpen_univ
    (fun z _ x=>congrFun (periodicLinearRouteOf_exact S A₀ axial z) x)
  have mT := comp univ m isOpen_univ
    (fun z _ x=>congrFun (periodicAdvanceOf_exact T A₀ z) x)
  have jaT := pair univ j a isOpen_univ jT aT
  have R := chain univ univ (fun z=>(j z,a z)) m isOpen_univ isOpen_univ
    (mapsTo_univ _ _) jaT mT
  exact finish univ j (m ∘ (fun z=>(j z,a z))) isOpen_univ jT R

#print axioms periodicFirstJet_deck
#print axioms original_prepared_periodic_forward_uses_both_actual_jets
#print axioms original_prepared_periodic_forward_jets_tame
end SAQG.Sections.Gravity.Hamilton09
