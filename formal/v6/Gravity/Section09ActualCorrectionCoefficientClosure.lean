import Gravity.Section09ActualCorrectionDirectionalJet
import Gravity.Section09ActualCorrectionFiniteExpansion

/-! From actual atomic base coefficients to the complete coefficient
list of the physical forcing differential operator: each term retains
a finite smooth real readout of the same actual native base jet. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialSecondJets
open MaterialLinearExpression

variable {H E I : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure CorrectionCoefficientAtOrder
    (d : Fin 4→H) (X : H→E) (f : H→ℝ) (O : Set H) (r : ℕ) where
  readout : CorrectionJet E r→ℝ
  domain : Set (CorrectionJet E r)
  open_domain : IsOpen domain
  smooth : ContDiffOn ℝ ∞ readout domain
  inside : MapsTo (actualCorrectionDirectionalJet d r X) O domain
  exact_readout : EqOn f (readout ∘ actualCorrectionDirectionalJet d r X) O

def HasRegularCorrectionCoefficient
    (d : Fin 4→H) (X : H→E) (f : H→ℝ) (O : Set H) : Prop :=
  ∃ r, Nonempty (CorrectionCoefficientAtOrder d X f O r)

namespace CorrectionCoefficientAtOrder

variable {d : Fin 4→H} {X : H→E} {O : Set H}

def liftOne {f : H→ℝ} {r : ℕ} (C : CorrectionCoefficientAtOrder d X f O r) :
    CorrectionCoefficientAtOrder d X f O (r+1) where
  readout := C.readout ∘ correctionJetValue
  domain := correctionJetValue ⁻¹' C.domain
  open_domain := C.open_domain.preimage (correction_jet_value_smooth r).continuous
  smooth := C.smooth.comp (correction_jet_value_smooth r).contDiffOn (fun _ h=>h)
  inside := fun q hq=>by
    change correctionJetValue (actualCorrectionDirectionalJet d (r+1) X q)∈C.domain
    rw [original_actual_directional_jet_value]
    exact C.inside hq
  exact_readout := fun q hq=>by
    change f q=C.readout (correctionJetValue (actualCorrectionDirectionalJet d (r+1) X q))
    rw [original_actual_directional_jet_value]
    exact C.exact_readout hq

def liftTo {f : H→ℝ} {r : ℕ} (C : CorrectionCoefficientAtOrder d X f O r) :
    (s : ℕ) → r≤s → CorrectionCoefficientAtOrder d X f O s
  | 0, h => by have hr : r=0 := by omega
               subst r
               exact C
  | s+1, h => if e : r=s+1 then e ▸ C else (C.liftTo s (by omega)).liftOne

def product {f g : H→ℝ} {r s : ℕ} (A : CorrectionCoefficientAtOrder d X f O r)
    (B : CorrectionCoefficientAtOrder d X g O s) :
    CorrectionCoefficientAtOrder d X (fun x=>f x*g x) O (max r s) := by
  let A' := A.liftTo (max r s) (le_max_left _ _)
  let B' := B.liftTo (max r s) (le_max_right _ _)
  refine ⟨fun j=>A'.readout j*B'.readout j,A'.domain∩B'.domain,
    A'.open_domain.inter B'.open_domain,(A'.smooth.mono inter_subset_left).mul
      (B'.smooth.mono inter_subset_right),?_,?_⟩
  · exact fun _ hx=>⟨A'.inside hx,B'.inside hx⟩
  · exact fun _ hx=> congrArg₂ (·*·) (A'.exact_readout hx) (B'.exact_readout hx)

def const (c : ℝ) : CorrectionCoefficientAtOrder d X (fun _=>c) O 0 :=
  ⟨fun _=>c,univ,isOpen_univ,contDiffOn_const,fun _ _=>mem_univ _,fun _ _=>rfl⟩

def takePartial {f : H→ℝ} {r : ℕ} (A : CorrectionCoefficientAtOrder d X f O r)
    (hO : IsOpen O) (hX : ContDiffOn ℝ ∞ X O) (i : Fin 4) :
    CorrectionCoefficientAtOrder d X (scalarPartial f (d i)) O (r+1) := by
  refine ⟨correctionDifferentiateOuter A.readout i,correctionJetValue ⁻¹' A.domain,
    A.open_domain.preimage (correction_jet_value_smooth r).continuous,
    original_correction_differentiate_outer_smooth r _ i A.open_domain A.smooth,?_,?_⟩
  · intro q hq
    change correctionJetValue (actualCorrectionDirectionalJet d (r+1) X q) ∈ A.domain
    rw [original_actual_directional_jet_value]
    exact A.inside hq
  · intro q hq
    have S := (A.smooth _ (A.inside hq)).contDiffAt (A.open_domain.mem_nhds (A.inside hq))
    exact (original_actual_correction_finite_jet_chain d X r i _ f hO hX A.exact_readout hq
      (S.differentiableAt (by simp))).symm

end CorrectionCoefficientAtOrder

def UsesNativeCorrectionCoefficients (d : Fin 4→H) (X : H→E) (O : Set H) :
    MaterialLinearExpression H I→Prop
  | .zero => True
  | .slot _ => True
  | .add A B => UsesNativeCorrectionCoefficients d X O A ∧ UsesNativeCorrectionCoefficients d X O B
  | .scale a A=>HasRegularCorrectionCoefficient d X a O ∧ UsesNativeCorrectionCoefficients d X O A
  | .diff v A=>(∃ i,d i=v) ∧ UsesNativeCorrectionCoefficients d X O A

theorem original_regular_correction_compiles_all_actual_coefficients
    (d : Fin 4→H) (X : H→E) {O : Set H} (hO : IsOpen O) (hX : ContDiffOn ℝ ∞ X O)
    (A : MaterialLinearExpression H I) (hA : UsesNativeCorrectionCoefficients d X O A) :
    ∀ t∈actualCorrectionExpand A,
      HasRegularCorrectionCoefficient d X t.coeff O ∧ ∀ v∈t.word,∃ i,d i=v := by
  induction A with
  | zero=>simp [actualCorrectionExpand]
  | slot i =>
    intro t ht
    have E : t=⟨fun _=>1,i,[]⟩ := by simpa only [actualCorrectionExpand,List.mem_singleton] using ht
    subst t
    exact ⟨⟨0,⟨CorrectionCoefficientAtOrder.const 1⟩⟩,by simp⟩
  | add A B ha hb =>
    intro t ht
    rcases List.mem_append.mp ht with hl | hr
    · exact ha hA.1 t hl
    · exact hb hA.2 t hr
  | scale a A ha =>
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    obtain ⟨r,⟨Ca⟩⟩ := hA.1
    obtain ⟨⟨n,⟨Cs⟩⟩,W⟩ := ha hA.2 s hs
    exact ⟨⟨max r n,⟨Ca.product Cs⟩⟩,W⟩
  | diff v A ha =>
    intro t ht
    obtain ⟨i,hi⟩ := hA.1
    obtain ⟨s,hs,E⟩ := List.mem_flatMap.mp ht
    obtain ⟨⟨n,⟨C⟩⟩,W⟩ := ha hA.2 s hs
    simp only [nativeCorrectionTermDiff,List.mem_cons,List.not_mem_nil,or_false] at E
    rcases E with rfl | rfl
    · subst v
      exact ⟨⟨n+1,⟨C.takePartial hO hX i⟩⟩,W⟩
    · refine ⟨⟨n,⟨C⟩⟩,fun w hw=>?_⟩
      rcases List.mem_cons.mp hw with rfl | hs
      · exact ⟨i,hi⟩
      · exact W _ hs

#print axioms CorrectionCoefficientAtOrder.takePartial
#print axioms original_regular_correction_compiles_all_actual_coefficients
end SAQG.Sections.Gravity.MaterialGramConnection
