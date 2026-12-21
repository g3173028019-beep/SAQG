import Gravity.Section09HamiltonCompactObservations
import Gravity.Section09MovingC4Topology
import Gravity.Section09HamiltonTameRightInverse

/-! Continuity of the actual complete directional jet jointly in a smooth
periodic section and its position, and compact ranges around each
currently admissible state. In the paired application the forcing is
not bounded over the whole space: the chosen neighborhood is local.
-/
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection

variable {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E] [UniformSpace E]

theorem RealTorusCinf.continuous_directional_joint_on_compact (S : RealTorusCinf I E)
    (K : Set TorusCover) (hK : IsCompact K) (d : Fin 4→TorusCover) (r : ℕ) :
    Continuous (fun z : E×K => actualCorrectionDirectionalJet d r (S.read z.1) z.2.1) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply continuous_pi
  intro w
  obtain ⟨n,_,v,V⟩ := Moving9.Site.directional_jet_is_iteratedFrechet (E:=I→ℝ) d r w
  have E : Continuous (fun z : E×K => (S.jetOnCompact n K z.1) z.2) :=
    continuous_eval.comp (((S.continuous_jetOnCompact n K hK).comp continuous_fst).prodMk continuous_snd)
  have F := (continuous_eval_const v).comp E
  convert F using 1
  funext z
  exact V _ isOpen_univ (S.smooth z.1).contDiffOn z.2.1 (mem_univ _)

theorem RealTorusCinf.actual_finite_jet_local_compact_range (S : RealTorusCinf I E)
    (d : Fin 4→TorusCover) (r : ℕ) (K : Set TorusCover) (hK : IsCompact K)
    (U : Set E) (hU : IsOpen U)
    (domain : Set (TorusCover×CorrectionJet (I→ℝ) r)) (hD : IsOpen domain)
    (x : E) (hx : x∈U)
    (actual : ∀ q∈K, (q,actualCorrectionDirectionalJet d r (S.read x) q)∈domain) :
    ∃ (V : Set E) (C : Set (TorusCover×CorrectionJet (I→ℝ) r)),
      IsOpen V ∧ x∈V ∧ V⊆U ∧ IsCompact C ∧ C⊆domain ∧
      ∀ y∈V,∀ q∈K,(q,actualCorrectionDirectionalJet d r (S.read y) q)∈C := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let G : E×K → TorusCover×CorrectionJet (I→ℝ) r :=
    fun z => (z.2.1,actualCorrectionDirectionalJet d r (S.read z.1) z.2.1)
  have gC : Continuous G := (continuous_subtypeVal.comp continuous_snd).prodMk
    (S.continuous_directional_joint_on_compact K hK d r)
  let f : K → TorusCover×CorrectionJet (I→ℝ) r := fun q => G (x,q)
  have fC : Continuous f := gC.comp (continuous_const.prodMk continuous_id)
  have refC : IsCompact (range f) := isCompact_range fC
  have refD : range f⊆domain := by rintro _ ⟨q,rfl⟩; exact actual q q.2
  obtain ⟨C,hC,RC,CD⟩ := exists_compact_between refC hD refD
  have pre : IsOpen (G ⁻¹' interior C) := isOpen_interior.preimage gC
  have subset : ({x} : Set E) ×ˢ (univ : Set K) ⊆ G ⁻¹' interior C := by
    rintro ⟨y,q⟩ ⟨hy,_⟩
    have eq : y=x := hy
    subst y
    exact RC ⟨q,rfl⟩
  obtain ⟨V,W,oV,_,vIn,wIn,VW⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ pre subset
  refine ⟨V∩U,C,oV.inter hU,⟨vIn rfl,hx⟩,inter_subset_right,hC,CD,?_⟩
  intro y hy q hq
  have e : (y,(⟨q,hq⟩ : K)) ∈ G ⁻¹' interior C := VW ⟨hy.1,wIn (mem_univ _)⟩
  exact interior_subset e

#print axioms RealTorusCinf.continuous_directional_joint_on_compact
#print axioms RealTorusCinf.actual_finite_jet_local_compact_range
end SAQG.Sections.Gravity.Hamilton09
