import Foundation.CounterstreamContactBranch

/-! The same finite two-leg contact determinant with general regular
retarded stiffness. The exact rescaling at p=0 leaves the nonzero
static stiffness in the implicit derivative. §4 lines 783–806. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
namespace SAQG.Foundation.CounterstreamMode
open Filter ContinuousLinearMap Complex
open scoped Topology
noncomputable section

def responseContactBlowup (d₁ d₂ χ : ℂ→ℂ) (p v : ℂ) : ℂ :=
  p^2*d₁ v*d₂ v-χ (p*v)*(d₁ v+d₂ v)

private theorem contactLineInvertible (F : ℂ→L[ℂ]ℂ) (h : F 1≠0) : F.IsInvertible := by
  have e (t : ℂ) : F t=t*F 1 := by
    simpa only [smul_eq_mul,mul_one] using F.map_smul t (1:ℂ)
  have hi : Function.Injective F := by
    intro u v hu
    rw [e u,e v] at hu
    exact mul_right_cancel₀ h hu
  have hs : Function.Surjective F := by
    intro z
    refine ⟨z/F 1,?_⟩
    rw [e,div_mul_cancel₀ _ h]
  exact ⟨ContinuousLinearEquiv.ofBijective F (LinearMap.ker_eq_bot.2 hi)
    (LinearMap.range_eq_top.2 hs), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

theorem actual_retarded_contact_regular_common_root (d₁ d₂ χ : ℂ→ℂ) (v₀ a : ℂ)
    (h₁ : ContDiffAt ℂ 1 d₁ v₀) (h₂ : ContDiffAt ℂ 1 d₂ v₀)
    (hχ : ContDiffAt ℂ 1 χ 0) (hg : χ 0≠0) (ha : a≠0)
    (h₀ : d₁ v₀+d₂ v₀=0)
    (hd : HasDerivAt (fun v=>d₁ v+d₂ v) a v₀) :
    ∃ V : ℂ→ℂ, V 0=v₀ ∧ ContDiffAt ℂ 1 V 0 ∧
      ∀ᶠ p in 𝓝 (0:ℂ),
        (p^2*d₁ (V p)-χ (p*V p))*(p^2*d₂ (V p)-χ (p*V p))-(χ (p*V p))^2=0 := by
  let f : ℂ × ℂ→ℂ := fun u=>responseContactBlowup d₁ d₂ χ u.1 u.2
  let x := ((0:ℂ),v₀)
  let j : ℂ→L[ℂ](ℂ × ℂ) := ContinuousLinearMap.inr ℂ ℂ ℂ
  have C₁ : ContDiffAt ℂ 1 (fun u : ℂ × ℂ=>d₁ u.2) x := h₁.comp x contDiff_snd.contDiffAt
  have C₂ : ContDiffAt ℂ 1 (fun u : ℂ × ℂ=>d₂ u.2) x := h₂.comp x contDiff_snd.contDiffAt
  have Cπ : ContDiffAt ℂ 1 (fun u : ℂ × ℂ=>u.1*u.2) x :=
    (contDiff_fst.mul contDiff_snd).contDiffAt
  have Cχ : ContDiffAt ℂ 1 (fun u : ℂ × ℂ=>χ (u.1*u.2)) x := by
    have h : ContDiffAt ℂ 1 χ (x.1*x.2) := by simpa [x] using hχ
    exact h.comp x Cπ
  have C : ContDiffAt ℂ 1 f x :=
    ((contDiff_fst.contDiffAt.pow 2).mul C₁ |>.mul C₂).sub (Cχ.mul (C₁.add C₂))
  have hF : f x=0 := by simp [f,x,responseContactBlowup,h₀]
  have hlo : HasDerivAt (fun v=>f (j v)) (-χ 0*a) v₀ := by
    have hh := hd.const_mul (-χ 0)
    simpa [x,j,f,responseContactBlowup,neg_mul] using hh
  have hdf : DifferentiableAt ℂ f x := C.differentiableAt (by norm_num)
  have hcomp := hdf.hasFDerivAt.comp v₀ j.hasFDerivAt
  have hE : (fderiv ℂ f x).comp j =
      (ContinuousLinearMap.smulRight (1 : ℂ→L[ℂ]ℂ) (-χ 0*a)) := by
    change HasFDerivAt (fun v=>f (j v)) _ v₀ at hcomp
    exact hcomp.unique hlo.hasFDerivAt
  have hI : ((fderiv ℂ f x).comp (.inr ℂ ℂ ℂ)).IsInvertible := by
    apply contactLineInvertible
    change ((fderiv ℂ f x).comp j) 1 ≠ 0
    rw [hE]
    simp [hg,ha]
  have hn : (1 : WithTop ℕ∞)≠0 := by norm_num
  let V := C.implicitFunction hn hI
  have hV0 : V 0=v₀ := C.implicitFunction_apply_self hn hI
  have hVc : ContDiffAt ℂ 1 V 0 := C.contDiffAt_implicitFunction hn hI
  have hZ : ∀ᶠ p in 𝓝 (0:ℂ),f (p,V p)=0 := by
    simpa only [V,x,hF] using C.eventually_apply_implicitFunction hn hI
  refine ⟨V,hV0,hVc,hZ.mono ?_⟩
  intro p hp
  change p^2*d₁ (V p)*d₂ (V p)-χ (p*V p)*(d₁ (V p)+d₂ (V p))=0 at hp
  linear_combination p^2*hp

theorem actual_retarded_contact_common_order_four (d₁ d₂ χ : ℂ) (gbar C₁ C₂ p : ℝ)
    (hg : 0<gbar) (hχ : gbar≤‖χ‖)
    (h₁ : ‖d₁‖≤C₁*p^2) (h₂ : ‖d₂‖≤C₂*p^2)
    (hdet : (d₁-χ)*(d₂-χ)-χ^2=0) :
    ‖d₁+d₂‖≤C₁*C₂*p^4/gbar := by
  have hprod : χ*(d₁+d₂)=d₁*d₂ := by linear_combination -hdet
  have hm := congrArg (fun z : ℂ=>‖z‖) hprod
  rw [norm_mul,norm_mul] at hm
  apply (le_div_iff₀ hg).2
  calc
    _ ≤ ‖χ‖*‖d₁+d₂‖ := by
      rw [mul_comm ‖d₁+d₂‖]
      exact mul_le_mul_of_nonneg_right hχ (norm_nonneg _)
    _ = ‖d₁‖*‖d₂‖ := hm
    _ ≤ (C₁*p^2)*(C₂*p^2) :=
      mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)
    _ = _ := by ring

#print axioms actual_retarded_contact_regular_common_root
#print axioms actual_retarded_contact_common_order_four
end
end SAQG.Foundation.CounterstreamMode
