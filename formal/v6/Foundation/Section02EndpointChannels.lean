import Foundation.PhysicalComparisonAction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! Section 2 literal positive work of the same indexed occupied
comparison Hamiltonian in the finite actual contact. Cross-end
commutation, local channel occupation and projective acceptance
are separate hypotheses; this is not completeness of the channels. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace BigOperators
open InnerProductSpace
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
 
def originalRelativeEndAngular (θp θq : ℝ)
    (bp₁ bp₂ bq₁ bq₂ : E→ₗ[ℂ]E) : E→ₗ[ℂ]E :=
  ((Real.sqrt (θp*θq):ℂ)⁻¹) • (bp₁.comp bq₂-bp₂.comp bq₁)

private theorem comparison_symm_comp (A B : E→ₗ[ℂ]E) (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (hc : ∀ v, A (B v)=B (A v)) : (A.comp B).IsSymmetric := by
  intro x y
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hA,hB,←hc]

theorem original_relative_end_angular_symmetric (θp θq : ℝ)
    (bp₁ bp₂ bq₁ bq₂ : E→ₗ[ℂ]E)
    (hp₁ : bp₁.IsSymmetric) (hp₂ : bp₂.IsSymmetric)
    (hq₁ : bq₁.IsSymmetric) (hq₂ : bq₂.IsSymmetric)
    (h₁ : ∀ v,bp₁ (bq₂ v)=bq₂ (bp₁ v)) (h₂ : ∀ v,bp₂ (bq₁ v)=bq₁ (bp₂ v)) :
    (originalRelativeEndAngular θp θq bp₁ bp₂ bq₁ bq₂).IsSymmetric := by
  unfold originalRelativeEndAngular
  exact ((comparison_symm_comp bp₁ bq₂ hp₁ hq₂ h₁).sub
    (comparison_symm_comp bp₂ bq₁ hp₂ hq₁ h₂)).smul
      (by rw [map_inv₀,Complex.conj_ofReal])

private theorem original_rejected_channel_energy (P : E→ₗ[ℂ]E) (hP : P.IsSymmetric)
    (hPP : P.comp P=P) (ψ : E) :
    (⟪ψ,((LinearMap.id : E→ₗ[ℂ]E)-P) ψ⟫_ℂ).re=‖((LinearMap.id : E→ₗ[ℂ]E)-P) ψ‖^2 := by
  let R := (LinearMap.id : E→ₗ[ℂ]E)-P
  have hR : R.IsSymmetric := LinearMap.IsSymmetric.id.sub hP
  have hPP' : P (P ψ)=P ψ := congrArg (fun A : E→ₗ[ℂ]E=>A ψ) hPP
  have hRR : R (R ψ)=R ψ := by
    change ψ-P ψ-P (ψ-P ψ)=ψ-P ψ
    rw [map_sub,hPP',sub_self,sub_zero]
  change (⟪ψ,R ψ⟫_ℂ).re=_
  have hEq : ⟪R ψ,R ψ⟫_ℂ=⟪ψ,R ψ⟫_ℂ := (hR ψ (R ψ)).trans
    (congrArg (fun v : E=>⟪ψ,v⟫_ℂ) hRR)
  rw [←hEq]
  have h : (⟪R ψ,R ψ⟫_ℂ).re=‖R ψ‖^2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜:=ℂ)]
    change (((‖R ψ‖:ℝ):ℂ)^2).re=_
    simp [pow_two,Complex.mul_re]
  exact h

variable {I C : Type} [Fintype I] [Fintype C]

theorem original_actual_contact_channel_energy
    (core : E→ₗ[ℂ]E) (weights : I→ℝ) (L : I→E→ₗ[ℂ]E)
    (J : C→ℝ) (P : C→E→ₗ[ℂ]E)
    (hL : ∀ i,(L i).IsSymmetric)
    (hP : ∀ c,(P c).IsSymmetric) (hPP : ∀ c,(P c).comp (P c)=P c) (ψ : E) :
    (⟪ψ,comparisonEndpointHamiltonian core weights L J P ψ⟫_ℂ).re =
      (⟪ψ,core ψ⟫_ℂ).re+
      (∑ i,weights i*‖L i ψ‖^2)+
      ∑ c,J c*‖((LinearMap.id : E→ₗ[ℂ]E)-P c) ψ‖^2 := by
  unfold comparisonEndpointHamiltonian
  simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,inner_add_right,
    inner_sum,inner_smul_right,Complex.add_re,LinearMap.comp_apply]
  change _ + (Complex.reCLM (∑ i,(weights i:ℂ)*⟪ψ,L i (L i ψ)⟫_ℂ))+
    (Complex.reCLM (∑ c,(J c:ℂ)*⟪ψ,((LinearMap.id : E→ₗ[ℂ]E)-P c) ψ⟫_ℂ))=_
  rw [map_sum,map_sum]
  have h₁ :
      (∑ i,Complex.reCLM ((weights i:ℂ)*⟪ψ,L i (L i ψ)⟫_ℂ)) =
      ∑ i, weights i*‖L i ψ‖^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [←hL i,inner_self_eq_norm_sq_to_K (𝕜:=ℂ)]
    change ((weights i:ℂ)*((‖L i ψ‖:ℝ):ℂ)^2).re=_
    simp [pow_two,Complex.mul_re,Complex.mul_im]
  have h₂ :
      (∑ c,Complex.reCLM ((J c:ℂ)*⟪ψ,((LinearMap.id : E→ₗ[ℂ]E)-P c) ψ⟫_ℂ)) =
      ∑ c, J c*‖((LinearMap.id : E→ₗ[ℂ]E)-P c) ψ‖^2 := by
    apply Finset.sum_congr rfl
    intro c _
    change ((J c:ℂ)*⟪ψ,((LinearMap.id : E→ₗ[ℂ]E)-P c) ψ⟫_ℂ).re=_
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      original_rejected_channel_energy (P c) (hP c) (hPP c) ψ]
  rw [h₁,h₂]

theorem original_actual_occupied_contact_energy_nonnegative
    (core : E→ₗ[ℂ]E) (weights : I→ℝ) (L : I→E→ₗ[ℂ]E)
    (J : C→ℝ) (P : C→E→ₗ[ℂ]E)
    (hL : ∀ i,(L i).IsSymmetric)
    (hP : ∀ c,(P c).IsSymmetric) (hPP : ∀ c,(P c).comp (P c)=P c)
    (hWeights : ∀ i,0≤weights i) (hJ : ∀ c,0≤J c) (ψ : E) :
    (⟪ψ,core ψ⟫_ℂ).re≤(⟪ψ,comparisonEndpointHamiltonian core weights L J P ψ⟫_ℂ).re := by
  rw [original_actual_contact_channel_energy core weights L J P hL hP hPP ψ]
  have ha : 0≤∑ i,weights i*‖L i ψ‖^2 :=
    Finset.sum_nonneg fun i _=>mul_nonneg (hWeights i) (sq_nonneg _)
  have hb : 0≤∑ c,J c*‖((LinearMap.id : E→ₗ[ℂ]E)-P c) ψ‖^2 :=
    Finset.sum_nonneg fun c _=>mul_nonneg (hJ c) (sq_nonneg _)
  linarith only [ha,hb]

#print axioms original_relative_end_angular_symmetric
#print axioms original_actual_contact_channel_energy
#print axioms original_actual_occupied_contact_energy_nonnegative
end SAQG.Foundation.WessZumino
