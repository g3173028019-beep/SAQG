import Quantum.Section07LorentzUncertainty
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! §7.5: differentiated actual affine force family A-jG. A is the
guide Hamiltonian shifted by its unperturbed ground energy. The
spectral upper bound is only required on the responding tangent. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Topology
open Filter InnerProductSpace
namespace SAQG.Quantum.Section07

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem original_affine_force_response
    (A G : E →L[ℂ] E) (hA : A.toLinearMap.IsSymmetric) (hG : G.toLinearMap.IsSymmetric)
    (Ω v : E) (hΩ : ‖Ω‖=1) (hGround : A Ω=0)
    (ψ : ℝ→E) (e : ℝ→ℝ) (e' : ℝ)
    (hψ0 : ψ 0=Ω) (he0 : e 0=0)
    (hψ : HasDerivAt ψ v 0) (he : HasDerivAt e e' 0)
    (hn : ∀ᶠ j in 𝓝 (0:ℝ), ‖ψ j‖=1)
    (hEigen : ∀ᶠ j in 𝓝 (0:ℝ), A (ψ j)-j • G (ψ j)=e j • ψ j) :
    A v = centeredObservable G.toLinearMap (measuredExpectation G.toLinearMap Ω) Ω ∧
    HasDerivAt (fun j=>measuredExpectation G.toLinearMap (ψ j))
      (2*measuredExpectation A.toLinearMap v) 0 := by
  have hAv : HasDerivAt (fun j=>A (ψ j)) (A v) 0 :=
    (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hψ
  have hGv : HasDerivAt (fun j=>G (ψ j)) (G v) 0 :=
    (G.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hψ
  have hL := HasDerivAt.sub hAv ((hasDerivAt_id (0:ℝ)).smul hGv)
  have hR := he.smul hψ
  have hLl : HasDerivAt (fun j=>A (ψ j)-j • G (ψ j))
      (A v-((0:ℝ) • G v+(1:ℝ) • G (ψ 0))) 0 := hL
  have hEe : (fun j=>A (ψ j)-j • G (ψ j)) =ᶠ[𝓝 (0:ℝ)] (fun j=>e j • ψ j) := hEigen
  have hder := (hLl.congr_of_eventuallyEq hEe.symm).unique hR
  change A v-(0 • G v+(1:ℝ) • G (ψ 0))=e 0 • v+e' • ψ 0 at hder
  rw [hψ0,he0,zero_smul,zero_add,one_smul,zero_smul,zero_add] at hder
  have hForceEigen : e' = -measuredExpectation G.toLinearMap Ω := by
    have hh := congrArg (fun z : E=>Complex.re ⟪Ω,z⟫_ℂ) hder
    change (⟪Ω,A v-G Ω⟫_ℂ).re=(⟪Ω,(e':ℂ) • Ω⟫_ℂ).re at hh
    have hAv0 : ⟪Ω,A v⟫_ℂ=0 := by
      have hhA : ⟪A Ω,v⟫_ℂ=⟪Ω,A v⟫_ℂ := hA Ω v
      rw [hGround,inner_zero_left] at hhA
      exact hhA.symm
    rw [inner_sub_right,hAv0,zero_sub,Complex.neg_re,inner_smul_right,
      ground_expectation_one Ω hΩ,mul_one,Complex.ofReal_re] at hh
    exact hh.symm
  have hcenter : A v = centeredObservable G.toLinearMap (measuredExpectation G.toLinearMap Ω) Ω := by
    change A v=G Ω-(measuredExpectation G.toLinearMap Ω:ℂ) • Ω
    rw [hForceEigen,neg_smul] at hder
    exact (sub_eq_iff_eq_add.mp hder).trans (by
      change -(measuredExpectation G.toLinearMap Ω • Ω)+G Ω=
        G Ω-measuredExpectation G.toLinearMap Ω • Ω
      rw [sub_eq_add_neg,add_comm])
  refine ⟨hcenter,?_⟩
  have hunit : (fun j=>(⟪ψ j,ψ j⟫_ℂ).re) =ᶠ[𝓝 (0:ℝ)] (fun _=>1) := hn.mono fun j hj=>by
    change (⟪ψ j,ψ j⟫_ℂ).re=1
    rw [inner_self_eq_norm_sq_to_K (𝕜:=ℂ),hj]; norm_num
  have hnD := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hψ.inner ℂ hψ)
  have hn' := (hnD.congr_of_eventuallyEq hunit.symm).unique (hasDerivAt_const 0 (1:ℝ))
  change (⟪ψ 0,v⟫_ℂ+⟪v,ψ 0⟫_ℂ).re=0 at hn'
  have hs : (⟪Ω,v⟫_ℂ).re=(⟪v,Ω⟫_ℂ).re := inner_re_symm (𝕜:=ℂ) Ω v
  rw [hψ0,Complex.add_re,hs] at hn'
  have hη : (⟪v,Ω⟫_ℂ).re=0 := by linarith only [hn']
  have heD := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hψ.inner ℂ hGv)
  change HasDerivAt (fun j=>measuredExpectation G.toLinearMap (ψ j))
    ((⟪ψ 0,G v⟫_ℂ+⟪v,G (ψ 0)⟫_ℂ).re) 0 at heD
  rw [hψ0,Complex.add_re] at heD
  have hGsym : (⟪Ω,G v⟫_ℂ).re=(⟪v,G Ω⟫_ℂ).re := by
    have hhG : ⟪G Ω,v⟫_ℂ=⟪Ω,G v⟫_ℂ := hG Ω v
    rw [←hhG]
    exact inner_re_symm (𝕜:=ℂ) _ _
  rw [hGsym] at heD
  have hEq : (⟪v,G Ω⟫_ℂ).re=measuredExpectation A.toLinearMap v := by
    change _=(⟪v,A v⟫_ℂ).re
    rw [hcenter]
    change _=(⟪v,G Ω-(measuredExpectation G.toLinearMap Ω:ℂ) • Ω⟫_ℂ).re
    rw [inner_sub_right,Complex.sub_re,inner_smul_right,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,hη,mul_zero,zero_mul,sub_zero,sub_zero]
  rw [hEq,←two_mul] at heD
  exact heD

theorem original_static_susceptibility_lower
    (A G : E →L[ℂ] E) (hA : A.toLinearMap.IsSymmetric) (hG : G.toLinearMap.IsSymmetric)
    (Ω v : E) (hΩ : ‖Ω‖=1) (hGround : A Ω=0)
    (ψ : ℝ→E) (e : ℝ→ℝ) (e' Λ : ℝ) (hΛ : 0<Λ)
    (hψ0 : ψ 0=Ω) (he0 : e 0=0)
    (hψ : HasDerivAt ψ v 0) (he : HasDerivAt e e' 0)
    (hn : ∀ᶠ j in 𝓝 (0:ℝ), ‖ψ j‖=1)
    (hEigen : ∀ᶠ j in 𝓝 (0:ℝ), A (ψ j)-j • G (ψ j)=e j • ψ j)
    (hTransitions : ‖A v‖^2≤Λ*measuredExpectation A.toLinearMap v) :
    2*generatorVariance G.toLinearMap Ω/Λ≤deriv (fun j=>measuredExpectation G.toLinearMap (ψ j)) 0 := by
  obtain ⟨hV,hχ⟩ := original_affine_force_response A G hA hG Ω v hΩ hGround ψ e e'
    hψ0 he0 hψ he hn hEigen
  rw [hχ.deriv]
  unfold generatorVariance
  rw [←hV]
  apply (div_le_iff₀ hΛ).2
  linarith only [mul_le_mul_of_nonneg_left hTransitions (show 0≤(2:ℝ) by norm_num)]

#print axioms original_affine_force_response
#print axioms original_static_susceptibility_lower
end SAQG.Quantum.Section07
