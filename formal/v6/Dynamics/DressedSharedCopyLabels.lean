import Dynamics.DressedGraphRecoil

/-! Distinct-copy excitations in the truly shared finite mount. Copy
separation is proved on the original scalar number / occupied Dirac
records, rather than presumed from an external semiclassical N rule. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => ι×Copy
local notation "K" => κ×M
local notation "Matter" => DressedFiniteSea.Occup (K⊕K)×Occupation (K⊕K)

def originalQuietMatterCopyRecord (κ ι : Type*) :
    DressedFiniteSea.Occup ((κ×(ι×Copy))⊕(κ×(ι×Copy)))×Occupation ((κ×(ι×Copy))⊕(κ×(ι×Copy))) :=
  (DressedFiniteSea.quiet _,0)

def originalMatterCopyExcitationRecord (dirac : Bool) (t : κ) (i j : M) : Matter :=
  if dirac then (DressedFiniteSea.particleHole K (t,i) (t,j),0)
  else (DressedFiniteSea.quiet K,oneQuantum (Sum.inl (t,i))+oneQuantum (Sum.inr (t,j)))

theorem original_matter_copy_record_is_nonquiet (dirac : Bool) (t : κ) (i j : M) :
    originalMatterCopyExcitationRecord dirac t i j≠originalQuietMatterCopyRecord κ ι := by
  cases dirac
  · intro h
    have hh := congrArg (fun R : Matter => quanta R.2) h
    simp only [originalMatterCopyExcitationRecord,originalQuietMatterCopyRecord,Bool.false_eq_true,
      if_false,doubleQuantum_quanta,vacuum_quanta] at hh
    omega
  · intro h
    have hh := congrArg (fun R : Matter=>R.1 (Sum.inl (t,i))) h
    simp only [originalMatterCopyExcitationRecord,originalQuietMatterCopyRecord,if_true,
      DressedFiniteSea.particleHole,Function.update_self] at hh
    change true=false at hh
    contradiction

theorem original_product_copy_excitation_labels_injective
    {A : Type*} (quiet : A) (N : ℕ) :
    Function.Injective (fun p : (Fin N)×{v : A // v≠quiet} =>
      Function.update (fun _ : Fin N => quiet) p.1 p.2.1) := by
  intro p q h
  have hread : Function.update (fun _ : Fin N => quiet) p.1 p.2.1 p.1 =
      Function.update (fun _ : Fin N => quiet) q.1 q.2.1 p.1 := congrFun h p.1
  rw [Function.update_self] at hread
  have he : p.1=q.1 := by
    by_contra! hn
    have hv := Function.update_of_ne hn q.2.1 (fun _ : Fin N => quiet)
    exact p.2.2 (hread.trans hv)
  have hq : Function.update (fun _ : Fin N => quiet) q.1 q.2.1 p.1=q.2.1 := by
    rw [he,Function.update_self]
  exact Prod.ext he (Subtype.ext (hread.trans hq))

def actualOriginalSharedCopyMatterState (N : ℕ) (p : Fin N) (dirac : Bool)
    (t : κ) (i j : M) : Fin N→Matter :=
  Function.update (fun _ => originalQuietMatterCopyRecord κ ι) p
    (originalMatterCopyExcitationRecord dirac t i j)

theorem original_shared_mounted_copy_records_are_distinct (N : ℕ) (p q : Fin N) (h : p≠q)
    (d e : Bool) (t s : κ) (i j u v : M) :
    actualOriginalSharedCopyMatterState N p d t i j ≠
      actualOriginalSharedCopyMatterState N q e s u v := by
  intro hEq
  have hp := original_matter_copy_record_is_nonquiet d t i j
  have hq := original_matter_copy_record_is_nonquiet e s u v
  let l : (Fin N)×{x : Matter // x≠originalQuietMatterCopyRecord κ ι} :=
    ⟨p,⟨originalMatterCopyExcitationRecord d t i j,hp⟩⟩
  let r : (Fin N)×{x : Matter // x≠originalQuietMatterCopyRecord κ ι} :=
    ⟨q,⟨originalMatterCopyExcitationRecord e s u v,hq⟩⟩
  have he : l=r :=
    original_product_copy_excitation_labels_injective (originalQuietMatterCopyRecord κ ι) N hEq
  exact h (congrArg Prod.fst he)

#print axioms original_matter_copy_record_is_nonquiet
#print axioms original_shared_mounted_copy_records_are_distinct
end SAQG.Full.Dynamics
