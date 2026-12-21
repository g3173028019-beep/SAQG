import Quantum.Section07ForceGroundChart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Local real force-response eigenbranch from the actual normalized
complex finite-dimensional eigenproblem, by the inverse function
theorem and unitarity of scalar phase normalization. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Topology
open Filter InnerProductSpace ContinuousLinearMap
namespace SAQG.Quantum.Section07

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

theorem original_actual_affine_force_eigenbranch
    (A G : E→L[ℂ]E) (hA : A.toLinearMap.IsSymmetric) (hG : G.toLinearMap.IsSymmetric)
    (Ω : E) (hΩ : ‖Ω‖=1) (h0 : A Ω=0)
    (hSimple : ∀ z : E, ⟪Ω,z⟫_ℂ=0 → A z=0 → z=0) :
    ∃ (ψ : ℝ→E) (e : ℝ→ℝ), ψ 0=Ω ∧ e 0=0 ∧
      DifferentiableAt ℝ ψ 0 ∧ DifferentiableAt ℝ e 0 ∧
      (∀ᶠ j in 𝓝 (0:ℝ), ‖ψ j‖=1) ∧
      (∀ᶠ j in 𝓝 (0:ℝ), A (ψ j)-j • G (ψ j)=e j • ψ j) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let x : ForceChartInput E := (0,0,Ω)
  let F := actualForceResidual A G Ω
  obtain ⟨J,hJ⟩ := original_force_constraint_invertible A G hA Ω hΩ h0 hSimple
  have hD : HasStrictFDerivAt F (J : ForceChartInput E→L[ℂ]ForceChartInput E) x := by
    rw [hJ]
    exact original_force_constraint_derivative A G Ω
  have hFx : F x=0 := by
    change (0,⟪Ω,Ω⟫_ℂ-1,A Ω-(0:ℂ) • G Ω-(0:ℂ) • Ω)=0
    rw [ground_expectation_one Ω hΩ,h0]
    simp
  let V := hD.localInverse _ _ _
  have hV0 : V 0=x := hFx ▸ hD.localInverse_apply_image
  have hVD : DifferentiableAt ℂ V 0 := by
    have hd := hD.to_localInverse.hasFDerivAt.differentiableAt
    rw [hFx] at hd
    exact hd
  let path : ℝ →L[ℝ] ForceChartInput E := Complex.ofRealCLM.prod 0
  let u (j : ℝ) := (V (path j)).2.2
  let ec (j : ℝ) := (V (path j)).2.1
  let e (j : ℝ) := (ec j).re
  have hu0 : u 0=Ω := by
    change (V (path 0)).2.2=Ω
    rw [map_zero,hV0]
  have he0 : e 0=0 := by
    change ((V (path 0)).2.1).re=0
    rw [map_zero,hV0]
    rfl
  have hVD₀ : DifferentiableAt ℝ V (path 0) := by
    rw [map_zero]
    exact hVD.restrictScalars ℝ
  have hVp : DifferentiableAt ℝ (fun j=>V (path j)) 0 := hVD₀.comp 0 path.differentiableAt
  have hu : DifferentiableAt ℝ u 0 := hVp.snd.snd
  have he : DifferentiableAt ℝ e 0 := Complex.reCLM.differentiableAt.comp 0 hVp.snd.fst
  have hne0 : u 0≠0 := by
    intro h
    rw [hu0] at h
    rw [h,norm_zero] at hΩ
    exact zero_ne_one hΩ
  have hnorm : DifferentiableAt ℝ (fun j=>‖u j‖) 0 := DifferentiableAt.norm ℂ hu hne0
  have hnorm0 : ‖u 0‖=1 := hu0 ▸ hΩ
  let ψ (j : ℝ) := ‖u j‖⁻¹ • u j
  have hψ0 : ψ 0=Ω := by
    change ‖u 0‖⁻¹ • u 0=Ω
    rw [hnorm0,inv_one,one_smul,hu0]
  have hψ : DifferentiableAt ℝ ψ 0 := (hnorm.inv (by rw [hnorm0]; exact one_ne_zero)).smul hu
  have hchart := hD.eventually_right_inverse
  rw [hFx] at hchart
  have hpath : Tendsto path (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (path.continuous.continuousAt (x:=0)).tendsto
  have hh : ∀ᶠ j in 𝓝 (0:ℝ), F (V (path j))=path j := hpath.eventually hchart
  have hNormPos : 0<‖u 0‖ := by rw [hnorm0]; exact zero_lt_one
  have hunon : ∀ᶠ j in 𝓝 (0:ℝ), 0<‖u j‖ := hnorm.continuousAt.eventually (lt_mem_nhds hNormPos)
  have hunit : ∀ᶠ j in 𝓝 (0:ℝ), ‖ψ j‖=1 := hunon.mono fun j hj=>by
    change ‖‖u j‖⁻¹ • u j‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hj),inv_mul_cancel₀ hj.ne']
  refine ⟨ψ,e,hψ0,he0,hψ,he,hunit,?_⟩
  filter_upwards [hh,hunon] with j hj huj
  have hF : (V (path j)).1=(j:ℂ) := congrArg Prod.fst hj
  have hE : A (u j)-(V (path j)).1 • G (u j)-ec j • u j =0 :=
    congrArg (fun y : ForceChartInput E=>y.2.2) hj
  rw [hF,sub_eq_zero] at hE
  have hReal : (ec j).im=0 := by
    let K := A.toLinearMap-(j:ℂ) • G.toLinearMap
    have hK : K.IsSymmetric := hA.sub (hG.smul (Complex.conj_ofReal _))
    have hhK := hK.im_inner_self_apply (u j)
    change (⟪u j,A (u j)-(j:ℂ) • G (u j)⟫_ℂ).im=0 at hhK
    rw [hE,inner_smul_right,inner_self_eq_norm_sq_to_K (𝕜:=ℂ)] at hhK
    change (ec j*((‖u j‖:ℝ):ℂ)^2).im=0 at hhK
    have hq : (ec j).im*‖u j‖^2=0 := by
      simpa [pow_two,Complex.mul_im,Complex.mul_re] using hhK
    exact (mul_eq_zero.mp hq).resolve_right (pow_ne_zero _ huj.ne')
  have hEC : ec j = (e j:ℂ) := by
    apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    · rw [Complex.ofReal_im,hReal]
  rw [hEC] at hE
  change A (u j)-j • G (u j)=e j • u j at hE
  change A (‖u j‖⁻¹ • u j)-j • G (‖u j‖⁻¹ • u j)=e j • (‖u j‖⁻¹ • u j)
  rw [map_smul_of_tower,map_smul_of_tower,smul_comm j (‖u j‖⁻¹),smul_comm (e j) (‖u j‖⁻¹),
    ←smul_sub,hE]

#print axioms original_actual_affine_force_eigenbranch
end SAQG.Quantum.Section07
