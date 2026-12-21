import Quantum.Section05HodgeConstruction
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Exact finrank readouts of the genuine intrinsic shell maps.
The Hodge star pairs the degree-zero and degree-two harmonic spaces
without assuming equality of their multiplicities. Their identification
with topological Betti numbers is the separate global Hodge theorem. -/
noncomputable section
open Module End
namespace SAQG.Quantum.Section05
variable {V₀ V₁ V₂ : Type*}
  [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]

def actualHodgeScalarTopShellEquiv (H : HodgeSheetMaps V₀ V₁ V₂) (s : ℝ) :
    eigenspace H.L₀ s ≃ₗ[ℝ] eigenspace H.L₂ s := by
  let funF : eigenspace H.L₀ s→eigenspace H.L₂ s := fun f=>⟨H.star₀ f,by
    have HF := mem_eigenspace_iff.mp f.property
    change H.δ₁ (H.d₀ f)=s • (f:V₀) at HF
    apply mem_eigenspace_iff.mpr
    change H.d₁ (H.δ₂ (H.star₀ f))=s • H.star₀ f
    rw [H.starLap,HF,map_smul]⟩
  let funR : eigenspace H.L₂ s→eigenspace H.L₀ s := fun g=>⟨H.star₀.symm g,by
    have HG := mem_eigenspace_iff.mp g.property
    apply mem_eigenspace_iff.mpr
    change H.δ₁ (H.d₀ (H.star₀.symm g))=s • H.star₀.symm g
    apply H.star₀.injective
    rw [← H.starLap,LinearEquiv.apply_symm_apply,map_smul,LinearEquiv.apply_symm_apply]
    exact HG⟩
  exact
    { toFun := funF
      invFun := funR
      left_inv := fun _=>Subtype.ext (H.star₀.symm_apply_apply _)
      right_inv := fun _=>Subtype.ext (H.star₀.apply_symm_apply _)
      map_add' := fun x y=>Subtype.ext (H.star₀.map_add (x:V₀) y)
      map_smul' := fun c x=>Subtype.ext (H.star₀.map_smul c (x:V₀)) }

theorem actual_positive_hodge_shell_multiplicity (H : HodgeSheetMaps V₀ V₁ V₂)
    (s : ℝ) (hs : s≠0) [Module.Finite ℝ (eigenspace H.L₀ s)] :
    Module.finrank ℝ (eigenspace H.L₁ s)=2*Module.finrank ℝ (eigenspace H.L₀ s) := by
  rw [← (actualPositiveHodgeShellEquiv H s hs).finrank_eq,Module.finrank_prod,two_mul]

theorem actual_hodge_harmonic_mismatch (H : HodgeSheetMaps V₀ V₁ V₂) :
    let b₀ := (Module.finrank ℝ (eigenspace H.L₀ 0):ℤ)
    let b₁ := (Module.finrank ℝ (eigenspace H.L₁ 0):ℤ)
    let b₂ := (Module.finrank ℝ (eigenspace H.L₂ 0):ℤ)
    b₂=b₀ ∧ b₁-2*b₀=-(b₀-b₁+b₂) := by
  intro b₀ b₁ b₂
  have K : b₂=b₀ := by
    dsimp only [b₀,b₂]
    exact_mod_cast (actualHodgeScalarTopShellEquiv H 0).finrank_eq.symm
  exact ⟨K,by rw [K]; ring⟩

#print axioms actualHodgeScalarTopShellEquiv
#print axioms actual_positive_hodge_shell_multiplicity
#print axioms actual_hodge_harmonic_mismatch
end SAQG.Quantum.Section05
