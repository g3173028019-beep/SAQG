import Release.DeSitterJointGreen
import Release.CentreCompactGreen

/-! The constructed common-slab de Sitter modes supply, rather than
assume, a measurable scalar input and uniform norm envelope for the
actual normalized compact-resolvent measure. This is a mode
direct integral, not a claim of spatial finite propagation. -/
namespace SAQG.Release.ConformalScalarKG
open MeasureTheory Set SAQG.Release.CentreFibreMeasure
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000

def chosenSlabGreen (T : ℝ) (hT : 0≤T) (hT₁ : T<1) : (ℝ×ℝ)×ℝ→ℝ :=
  Classical.choose (deSitter_joint_slab_green T hT hT₁)

theorem chosenSlabGreen_mass_continuous (T : ℝ) (hT : 0≤T) (hT₁ : T<1)
    (p t : ℝ) (ht : t∈Icc (0:ℝ) T) :
    Continuous (fun m => chosenSlabGreen T hT hT₁ ((p,m),t)) := by
  have H := (Classical.choose_spec (deSitter_joint_slab_green T hT hT₁)).1
  let e : ℝ→(ℝ×ℝ)×ℝ := fun m => ((p,m),t)
  have he : Continuous e := by fun_prop
  exact continuousOn_univ.mp (H.comp he.continuousOn (fun m _ => ⟨mem_univ (p,m),ht⟩))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem deSitter_slab_spectral_integrable (T : ℝ) (hT : 0≤T) (hT₁ : T<1)
    (R : H→L[ℂ]H) (hR : IsSelfAdjoint R) (hs : spectrum ℝ R ⊆ Icc 0 1)
    (u : H) (p t : ℝ) (ht : t∈Icc (0:ℝ) T) :
    let g := fun m s => chosenSlabGreen T hT hT₁ ((p,m),s)
    let C := Real.sqrt (Real.exp ((1+2*(deSitterScale T)^2+2*deSitterScale T)*t))
    Integrable (fun r => compactGreen R g r t) (vectorMeasure R hR u) ∧
      ‖geometricVectorGreen R hR g u t‖ ≤ ‖u‖^2*C := by
  intro g C
  have hm : Measurable (fun r => compactGreen R g r t) := by
    unfold compactGreen
    have hm₁ : Measurable (fun r : spectrum ℝ R => (r:ℝ)⁻¹-1) :=
      measurable_subtypeVal.inv.sub measurable_const
    have hm₂ : Measurable (fun r : spectrum ℝ R => g ((r:ℝ)⁻¹-1) t) :=
      (chosenSlabGreen_mass_continuous T hT hT₁ p t ht).measurable.comp hm₁
    exact Measurable.ite (measurableSet_lt measurable_const measurable_subtypeVal) hm₂ measurable_const
  have hb (m : ℝ) (hM : 0≤m) : ‖g m t‖≤C := by
    have H := (Classical.choose_spec (deSitter_joint_slab_green T hT hT₁)).2.2.1 p m t hM ht
    have hC : 0≤C := Real.sqrt_nonneg _
    apply (sq_le_sq₀ (norm_nonneg _) hC).1
    rw [Real.norm_eq_abs,sq_abs]
    simp only [C,Real.sq_sqrt (Real.exp_pos _).le]
    exact H
  exact geometricVectorGreen_bound R hR hs g u t C (Real.sqrt_nonneg _) hm.aestronglyMeasurable hb

#print axioms chosenSlabGreen_mass_continuous
#print axioms deSitter_slab_spectral_integrable
end
end SAQG.Release.ConformalScalarKG
