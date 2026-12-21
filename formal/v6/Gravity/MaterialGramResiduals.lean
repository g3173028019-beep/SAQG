import Gravity.MaterialMovingGram
import Mathlib.Analysis.Calculus.MeanValue

/-! Residual identities from the *actual* Gram acceleration equations,
and separate one-dimensional recovery of the compatible integration constants.
No Cauchy--Kowalevski existence theorem is used here. -/

open Filter Set
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
noncomputable section
set_option maxHeartbeats 950000
set_option linter.constructorNameAsVariable false

section Pointwise
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def prescribedAi (g : H→H→H→ℝ) (s i : H) (x : H) : ℝ :=
  scalarPartial (g s i) s x-scalarPartial (g s s) i x/2

def gramResidual (κ : ℝ) (F : H→Laboratory) (U C : H→M3) (g : H→H→H→ℝ)
    (u v : H) (x : H) : ℝ :=
  inducedGram κ F U C u v x-g u v x

private theorem inducedGram_analytic' (κ : ℝ) {F : H→Laboratory}
    {U C : H→M3} {x : H} (h : AnalyticFieldAt F U C x) (u v : H) :
    AnalyticAt ℝ (inducedGram κ F U C u v) x :=
  targetPair_analytic κ (targetVelocity_analytic h.lab h.compact h.inverse u)
    (targetVelocity_analytic h.lab h.compact h.inverse v)

private theorem partial_sub {f g : H→ℝ} {x : H} (u : H)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    scalarPartial (fun q => f q-g q) u x=scalarPartial f u x-scalarPartial g u x := by
  unfold scalarPartial
  rw [fderiv_fun_sub hf hg]
  rfl

private theorem partial_congr {f g : H→ℝ} {x : H}
    (h : f=ᶠ[𝓝 x] g) (u : H) : scalarPartial f u x=scalarPartial g u x := by
  unfold scalarPartial
  rw [h.fderiv_eq]

theorem true_time_mixed_residuals (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {x : H}
    (h : AnalyticFieldAt F U C x) (g : H→H→H→ℝ) (s i : H)
    (hgss : DifferentiableAt ℝ (g s s) x) (hgsi : DifferentiableAt ℝ (g s i) x)
    (hss : targetPair κ (secondForm F U C s s x) (targetVelocity F U C s x)
      = scalarPartial (g s s) s x/2)
    (hsi : targetPair κ (secondForm F U C s s x) (targetVelocity F U C i x)
      = prescribedAi g s i x) :
    scalarPartial (gramResidual κ F U C g s s) s x=0 ∧
    scalarPartial (gramResidual κ F U C g s i) s x=
      scalarPartial (gramResidual κ F U C g s s) i x/2 := by
  have hr := length_and_mixed_acceleration κ h s i
  dsimp only at hr
  have hlen := hr.1
  have hmix := hr.2
  rw [hss] at hlen
  rw [hsi] at hmix
  unfold prescribedAi derivedAi at hmix
  unfold gramResidual
  rw [partial_sub s (inducedGram_analytic' κ h s s).differentiableAt hgss,
    partial_sub s (inducedGram_analytic' κ h s i).differentiableAt hgsi,
    partial_sub i (inducedGram_analytic' κ h s s).differentiableAt hgss]
  constructor <;> linarith

private theorem scalarPartial_analytic {f : H→ℝ} {x : H} (h : AnalyticAt ℝ f x) (u : H) :
    AnalyticAt ℝ (scalarPartial f u) x := by
  let ev : (H→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) u
  exact (ev.analyticAt (fderiv ℝ f x)).comp h.fderiv

private theorem scalarPartial_sub_eq {f g : H→ℝ} {x : H} (u : H)
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    scalarPartial (fun q => f q-g q) u =ᶠ[𝓝 x]
      fun q => scalarPartial f u q-scalarPartial g u q := by
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with q h1 h2
  exact partial_sub u h1.differentiableAt h2.differentiableAt

/-- After the actual time and mixed residuals vanish on the common local
slice, the true spatial acceleration rows propagate zero second spatial residual. -/
theorem true_spatial_residual_second (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {x : H}
    (h : AnalyticFieldAt F U C x) (g : H→H→H→ℝ) (s i j : H)
    (hgij : AnalyticAt ℝ (g i j) x)
    (hss : inducedGram κ F U C s s =ᶠ[𝓝 x] g s s)
    (hsi : inducedGram κ F U C s i =ᶠ[𝓝 x] g s i)
    (hsj : inducedGram κ F U C s j =ᶠ[𝓝 x] g s j)
    (hij :
      let X := targetVelocity F U C
      let B := secondForm F U C
      2*targetPair κ (B s s x) (B i j x)=
        scalarPartial (prescribedAi g s j) i x+
        scalarPartial (prescribedAi g s i) j x-
        scalarPartial (scalarPartial (g i j) s) s x+
        2*targetPair κ (B s i x) (B s j x)+
        2*targetPair κ (targetCurvature (X s x) (X i x) (X s x)) (X j x)) :
    scalarPartial (scalarPartial (gramResidual κ F U C g i j) s) s x=0 := by
  have hai : derivedAi κ F U C s i =ᶠ[𝓝 x] prescribedAi g s i := by
    filter_upwards [hsi.eventually_nhds,hss.eventually_nhds] with q hi hs
    unfold derivedAi prescribedAi
    rw [partial_congr hi s,partial_congr hs i]
  have haj : derivedAi κ F U C s j =ᶠ[𝓝 x] prescribedAi g s j := by
    filter_upwards [hsj.eventually_nhds,hss.eventually_nhds] with q hi hs
    unfold derivedAi prescribedAi
    rw [partial_congr hi s,partial_congr hs j]
  have hs_actual := full_target_Gram_acceleration κ h s i j
  rw [partial_congr haj i,partial_congr hai j] at hs_actual
  have hΔ : scalarPartial (scalarPartial (inducedGram κ F U C i j) s) s x=
      scalarPartial (scalarPartial (g i j) s) s x := by
    dsimp only at hs_actual hij
    linarith
  unfold gramResidual
  rw [partial_congr (scalarPartial_sub_eq s (inducedGram_analytic' κ h i j) hgij) s,
    partial_sub s (scalarPartial_analytic (inducedGram_analytic' κ h i j) s).differentiableAt
      (scalarPartial_analytic hgij s).differentiableAt,hΔ,sub_self]

end Pointwise

section Integration
variable {a b s₀ : ℝ}

theorem recover_zero_from_first_deriv {f : ℝ→ℝ}
    (hs : s₀∈Ioo a b) (hC : DifferentiableOn ℝ f (Ioo a b))
    (hD : ∀ s∈Ioo a b, deriv f s=0) (hi : f s₀=0) :
    Set.EqOn f (fun _ => 0) (Ioo a b) := by
  apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected hC
    (differentiableOn_const (0:ℝ)) ?_ hs hi
  intro l hl
  rw [hD l hl,deriv_const]

theorem recover_zero_from_second_deriv {f : ℝ→ℝ}
    (hs : s₀∈Ioo a b) (hC : DifferentiableOn ℝ f (Ioo a b))
    (hC' : DifferentiableOn ℝ (deriv f) (Ioo a b))
    (hD : ∀ s∈Ioo a b, deriv (deriv f) s=0) (hi : f s₀=0) (hi' : deriv f s₀=0) :
    Set.EqOn f (fun _ => 0) (Ioo a b) :=
  recover_zero_from_first_deriv hs hC (recover_zero_from_first_deriv hs hC' hD hi') hi

end Integration

#print axioms true_time_mixed_residuals
#print axioms true_spatial_residual_second
#print axioms recover_zero_from_second_deriv

end
end SAQG.Sections.Gravity.MaterialGramConnection

