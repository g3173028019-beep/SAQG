import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! §5.2 exact/coexact positive Hodge shell and the common-cutoff
determinant cancellation. The differential/codifferential/star laws are
kept separate from analytic realization on a smooth closed sheet. -/
noncomputable section
open Module End
namespace SAQG.Quantum.Section05

variable {V₀ V₁ V₂ : Type*}
  [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]

structure HodgeSheetMaps (V₀ V₁ V₂ : Type*) [AddCommGroup V₀] [Module ℝ V₀]
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂] where
  d₀ : V₀→ₗ[ℝ] V₁
  d₁ : V₁→ₗ[ℝ] V₂
  δ₁ : V₁→ₗ[ℝ] V₀
  δ₂ : V₂→ₗ[ℝ] V₁
  star₀ : V₀≃ₗ[ℝ] V₂
  dd : ∀ f,d₁ (d₀ f)=0
  δδ : ∀ g,δ₁ (δ₂ g)=0
  starLap : ∀ f,d₁ (δ₂ (star₀ f))=star₀ (δ₁ (d₀ f))

def HodgeSheetMaps.L₀ (H : HodgeSheetMaps V₀ V₁ V₂) : End ℝ V₀ := H.δ₁.comp H.d₀
def HodgeSheetMaps.L₁ (H : HodgeSheetMaps V₀ V₁ V₂) : End ℝ V₁ :=
  H.d₀.comp H.δ₁+H.δ₂.comp H.d₁
def HodgeSheetMaps.L₂ (H : HodgeSheetMaps V₀ V₁ V₂) : End ℝ V₂ := H.d₁.comp H.δ₂

/-- Canonical exact+coexact synthesis and the converse coordinates at a
nonzero eigenvalue. Both scalar factors are imposed by the original
one-form eigen-equation, rather than independently chosen atoms. -/
def actualPositiveHodgeShellEquiv (H : HodgeSheetMaps V₀ V₁ V₂)
    (s : ℝ) (hs : s≠0) :
    (eigenspace H.L₀ s × eigenspace H.L₀ s) ≃ₗ[ℝ] eigenspace H.L₁ s := by
  let toShell : V₀×V₀→ₗ[ℝ] V₁ :=
    (H.d₀.comp (LinearMap.fst ℝ V₀ V₀))+
      ((H.δ₂.comp H.star₀.toLinearMap).comp (LinearMap.snd ℝ V₀ V₀))
  let fromShell : V₁→ₗ[ℝ] V₀×V₀ :=
    (s⁻¹ • H.δ₁).prod (s⁻¹ • (H.star₀.symm.toLinearMap.comp H.d₁))
  have TO (f g : eigenspace H.L₀ s) : toShell (f,g)∈eigenspace H.L₁ s := by
    have hf := mem_eigenspace_iff.mp f.property
    have hg := mem_eigenspace_iff.mp g.property
    change H.δ₁ (H.d₀ f)=s • (f:V₀) at hf
    change H.δ₁ (H.d₀ g)=s • (g:V₀) at hg
    have E := H.starLap (g:V₀)
    rw [hg,map_smul] at E
    apply mem_eigenspace_iff.mpr
    change H.L₁ (H.d₀ f+H.δ₂ (H.star₀ g))=s • (H.d₀ f+H.δ₂ (H.star₀ g))
    rw [map_add]
    change (H.d₀ (H.δ₁ (H.d₀ f))+H.δ₂ (H.d₁ (H.d₀ f))) +
      (H.d₀ (H.δ₁ (H.δ₂ (H.star₀ g)))+H.δ₂ (H.d₁ (H.δ₂ (H.star₀ g)))) = _
    rw [hf,H.dd,H.δδ,E,map_zero,map_zero,add_zero,zero_add,map_smul,map_smul,smul_add]
  have FROM (v : eigenspace H.L₁ s) :
      (fromShell v).1 ∈ eigenspace H.L₀ s ∧ (fromShell v).2 ∈ eigenspace H.L₀ s := by
    have HV := mem_eigenspace_iff.mp v.property
    change H.d₀ (H.δ₁ v)+H.δ₂ (H.d₁ v)=s • (v:V₁) at HV
    have E₀ := congrArg H.δ₁ HV
    rw [map_add,H.δδ,add_zero,map_smul] at E₀
    have E₂ := congrArg H.d₁ HV
    rw [map_add,H.dd,zero_add,map_smul] at E₂
    have ST := H.starLap (H.star₀.symm (H.d₁ v))
    rw [LinearEquiv.apply_symm_apply,E₂] at ST
    have E := congrArg H.star₀.symm ST
    rw [map_smul,LinearEquiv.symm_apply_apply] at E
    constructor
    · apply mem_eigenspace_iff.mpr
      change H.δ₁ (H.d₀ (s⁻¹ • H.δ₁ v))=s • (s⁻¹ • H.δ₁ v)
      rw [map_smul,map_smul,E₀,smul_smul,smul_smul,inv_mul_cancel₀ hs,mul_inv_cancel₀ hs]
    · apply mem_eigenspace_iff.mpr
      change H.δ₁ (H.d₀ (s⁻¹ • H.star₀.symm (H.d₁ v)))=s • (s⁻¹ • H.star₀.symm (H.d₁ v))
      rw [map_smul,map_smul,← E,smul_smul,smul_smul,inv_mul_cancel₀ hs,mul_inv_cancel₀ hs]
  let T : (eigenspace H.L₀ s × eigenspace H.L₀ s)→ₗ[ℝ] eigenspace H.L₁ s :=
    { toFun := fun w=>⟨toShell (w.1,w.2),TO w.1 w.2⟩
      map_add' := fun f g=>by
        apply Subtype.ext
        change toShell (((f.1:V₀),(f.2:V₀))+((g.1:V₀),(g.2:V₀)))=
          toShell ((f.1:V₀),(f.2:V₀))+toShell ((g.1:V₀),(g.2:V₀))
        exact toShell.map_add _ _
      map_smul' := fun r f=>by
        apply Subtype.ext
        change toShell (r • ((f.1:V₀),(f.2:V₀)))=r • toShell ((f.1:V₀),(f.2:V₀))
        exact toShell.map_smul _ _ }
  let R : eigenspace H.L₁ s→ₗ[ℝ] (eigenspace H.L₀ s × eigenspace H.L₀ s) :=
    { toFun := fun v=>(⟨(fromShell v).1,(FROM v).1⟩,⟨(fromShell v).2,(FROM v).2⟩)
      map_add' := fun x y=>Prod.ext (Subtype.ext (congrArg Prod.fst (fromShell.map_add (x:V₁) y)))
        (Subtype.ext (congrArg Prod.snd (fromShell.map_add (x:V₁) y)))
      map_smul' := fun r x=>Prod.ext (Subtype.ext (congrArg Prod.fst (fromShell.map_smul r (x:V₁))))
        (Subtype.ext (congrArg Prod.snd (fromShell.map_smul r (x:V₁)))) }
  refine { T with invFun := R, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨f,g⟩
    have hf := mem_eigenspace_iff.mp f.property
    have hg := mem_eigenspace_iff.mp g.property
    change H.δ₁ (H.d₀ f)=s • (f:V₀) at hf
    change H.δ₁ (H.d₀ g)=s • (g:V₀) at hg
    apply Prod.ext <;> apply Subtype.ext
    · change s⁻¹ • H.δ₁ (H.d₀ f+H.δ₂ (H.star₀ g))=(f:V₀)
      rw [map_add,H.δδ,add_zero,hf,smul_smul,inv_mul_cancel₀ hs,one_smul]
    · change s⁻¹ • H.star₀.symm (H.d₁ (H.d₀ f+H.δ₂ (H.star₀ g)))=(g:V₀)
      rw [map_add,H.dd,zero_add,H.starLap,LinearEquiv.symm_apply_apply,hg,
        smul_smul,inv_mul_cancel₀ hs,one_smul]
  · intro v
    have HV := mem_eigenspace_iff.mp v.property
    change H.d₀ (H.δ₁ v)+H.δ₂ (H.d₁ v)=s • (v:V₁) at HV
    apply Subtype.ext
    change H.d₀ (s⁻¹ • H.δ₁ v)+H.δ₂ (H.star₀ (s⁻¹ • H.star₀.symm (H.d₁ v)))=(v:V₁)
    rw [map_smul,map_smul,LinearEquiv.apply_symm_apply,map_smul,← smul_add,HV,
      smul_smul,inv_mul_cancel₀ hs,one_smul]

/-- The matched finite cutoff uses the same positive scalar spectral
trace twice in the one-form sector. The constrained Proca prescription
removes one scalar trace, and the normal comparison removes the other.
Thus every such cutoff gives the same harmonic-only answer. -/
theorem hodge_common_cutoff_euler (positiveScalarLog b₀ b₁ hbar z μSq : ℝ) :
    hbar/2*((2*positiveScalarLog+b₁*Real.log (z/μSq))-
      (positiveScalarLog+b₀*Real.log (z/μSq))-
      (positiveScalarLog+b₀*Real.log (z/μSq))) =
      hbar/2*(b₁-2*b₀)*Real.log (z/μSq) := by ring

/-- With the source's Euler-characteristic rule for the integrated
sheet curvature, this is precisely the response shift B' of a
tangential Proca comparison and not a shift in the normal channel. -/
theorem hodge_normal_comparison_euler_shift (hbar μSq t z₁ : ℝ) (z : ℝ→ℝ)
    (hz : HasDerivAt z z₁ t) (hp : 0<z t) (hμ : 0<μSq) :
    HasDerivAt (fun u=>hbar/(8*Real.pi)*Real.log (z u/μSq))
      (hbar*z₁/(8*Real.pi*z t)) t := by
  have H := ((hz.div_const μSq).log (div_ne_zero hp.ne' hμ.ne')).const_mul (hbar/(8*Real.pi))
  convert H using 1
  field_simp [hp.ne',hμ.ne',Real.pi_ne_zero]

#print axioms actualPositiveHodgeShellEquiv
#print axioms hodge_common_cutoff_euler
#print axioms hodge_normal_comparison_euler_shift
end SAQG.Quantum.Section05
