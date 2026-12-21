import Gravity.MaterialCKAnalyticSolve
import Gravity.MaterialActualMixedRankPersistence
import Gravity.MaterialActualHarmonicGradientPersistence
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Exact ordered finite solve for the source harmonic matrices.
This file derives the output limit, not an input that C is already
close to its limiting array. Identifying the actual launched
normalized acceleration pair and correction matrices is a separate
field-jet step, and these definitions retain that interface. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open Matrix Filter Set SAQG.Sections.Gravity.MaterialGramProjection
open scoped Matrix Topology Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1400000

def sourceLeadingMixedHarmonic (n c₁ c₂ η y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos (n*y)/n, 0, -Real.sin (n*y);
      Real.sin (n*y), 0, (n+c₁/n)*Real.cos (n*y)+c₂*Real.sin (n*y);
      0,1,η]

def sourceLeadingHarmonicMinor (n c₁ c₂ y : ℝ) : ℝ :=
  1+(c₁/n^2)*Real.cos (n*y)^2+(c₂/n)*Real.sin (n*y)*Real.cos (n*y)

def sourceLeadingTimeForcing (n ζ y : ℝ) : Fin 3→ℝ :=
  ![-ζ*Real.sin (n*y),ζ*n*Real.cos (n*y),0]

theorem original_source_leading_minor_exact (n c₁ c₂ η y : ℝ) (hn : n≠0) :
    (sourceLeadingMixedHarmonic n c₁ c₂ η y).det = -sourceLeadingHarmonicMinor n c₁ c₂ y := by
  rw [Matrix.det_fin_three]
  simp [sourceLeadingMixedHarmonic,sourceLeadingHarmonicMinor]
  have T := Real.sin_sq_add_cos_sq (n*y)
  field_simp [hn]
  linear_combination -(n^2)*T

theorem original_source_leading_third_time_coefficient
    (n c₁ c₂ η ζ y : ℝ) (hn : n≠0) (hD : sourceLeadingHarmonicMinor n c₁ c₂ y ≠ 0) :
    ((sourceLeadingMixedHarmonic n c₁ c₂ η y)⁻¹ *ᵥ sourceLeadingTimeForcing n ζ y) 2 =
      ζ/sourceLeadingHarmonicMinor n c₁ c₂ y := by
  let L := sourceLeadingMixedHarmonic n c₁ c₂ η y
  let S := L⁻¹ *ᵥ sourceLeadingTimeForcing n ζ y
  let b := Real.sin (n*y)
  let a := Real.cos (n*y)
  let B := (n+c₁/n)*a+c₂*b
  let D := sourceLeadingHarmonicMinor n c₁ c₂ y
  have hL : L.det≠0 := by
    change (sourceLeadingMixedHarmonic n c₁ c₂ η y).det≠0
    rw [original_source_leading_minor_exact n c₁ c₂ η y hn]
    exact neg_ne_zero.mpr hD
  have H : L *ᵥ S = sourceLeadingTimeForcing n ζ y := by
    unfold S
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hL),one_mulVec]
  have ha : (a/n)*S 0-b*S 2= -ζ*b := by
    have h := congrArg (fun f : Fin 3→ℝ=>f 0) H
    change (L *ᵥ S) 0=_ at h
    simpa [L,sourceLeadingMixedHarmonic,sourceLeadingTimeForcing,Matrix.mulVec,dotProduct,
      Fin.sum_univ_three, sub_eq_add_neg, a,b] using h
  have hb : b*S 0+B*S 2=ζ*n*a := by
    have h := congrArg (fun f : Fin 3→ℝ=>f 1) H
    simpa [L,sourceLeadingMixedHarmonic,sourceLeadingTimeForcing,Matrix.mulVec,dotProduct,
      Fin.sum_univ_three, a,b,B] using h
  have T : b^2+a^2=1 := Real.sin_sq_add_cos_sq (n*y)
  have hDb : (a/n)*B+b*b=D := by
    change (a/n)*((n+c₁/n)*a+c₂*b)+b*b = 1+(c₁/n^2)*a^2+(c₂/n)*b*a
    field_simp [hn]
    linear_combination n^2*T
  have hζ : (a/n)*(ζ*n*a) - b*(-ζ*b)=ζ := by
    field_simp [hn]
    linear_combination ζ*T
  have hs : D*S 2=ζ := calc
    D*S 2 = (a/n)*(b*S 0+B*S 2)-b*((a/n)*S 0-b*S 2) := by rw [←hDb]; ring
    _ = _ := by rw [ha,hb,hζ]
  exact (eq_div_iff hD).2 (by simpa only [mul_comm] using hs)

def fromInverseGradientCoefficients (g : ℝ×ℝ) (V : Fin 3→ℝ) : Fin 3→ℝ :=
  ![g.1*V 0,g.2*V 1,V 2]

def finiteGradientTimeSolve (L X Z : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3→ℝ)
    (g : ℝ×ℝ) : Fin 3→ℝ :=
  fromInverseGradientCoefficients g ((actualHarmonicGradientTemplate L X Z g.1 g.2)⁻¹ *ᵥ b)

private theorem actual_time_coefficients_base_change_continuous :
    Continuous (fun p : (ℝ×ℝ) × (Fin 3→ℝ) => fromInverseGradientCoefficients p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_fst.comp continuous_fst).mul ((continuous_apply 0).comp continuous_snd)
  · exact (continuous_snd.comp continuous_fst).mul ((continuous_apply 1).comp continuous_snd)
  · change Continuous (fun x : (ℝ×ℝ) × (Fin 3→ℝ) => x.2 2)
    exact (continuous_apply (2:Fin 3)).comp continuous_snd

theorem original_source_finite_gradient_time_limit
    (n c₁ c₂ η ζ y : ℝ) (X Z : Matrix (Fin 3) (Fin 3) ℝ)
    (hn : n≠0) (hD : sourceLeadingHarmonicMinor n c₁ c₂ y ≠ 0) :
    Tendsto (finiteGradientTimeSolve (sourceLeadingMixedHarmonic n c₁ c₂ η y)
      X Z (sourceLeadingTimeForcing n ζ y)) (𝓝 (0:ℝ×ℝ))
      (𝓝 (![0,0,ζ/sourceLeadingHarmonicMinor n c₁ c₂ y] : Fin 3→ℝ)) := by
  let L := sourceLeadingMixedHarmonic n c₁ c₂ η y
  let b := sourceLeadingTimeForcing n ζ y
  have hL : L.det ≠ 0 := by
    change (sourceLeadingMixedHarmonic n c₁ c₂ η y).det ≠ 0
    rw [original_source_leading_minor_exact n c₁ c₂ η y hn]
    exact neg_ne_zero.mpr hD
  have M : AnalyticRows (fun g : ℝ×ℝ => actualHarmonicGradientTemplate L X Z g.1 g.2) 0 := by
    intro i j
    change AnalyticAt ℝ (fun g : ℝ×ℝ => L i j + g.1*X i j + g.2*Z i j) 0
    exact (analyticAt_const.add (analyticAt_fst.mul analyticAt_const)).add
      (analyticAt_snd.mul analyticAt_const)
  have dL : (actualHarmonicGradientTemplate L X Z (0 : ℝ×ℝ).1 (0 : ℝ×ℝ).2).det≠0 := by
    change (actualHarmonicGradientTemplate L X Z 0 0).det≠0
    rw [actualHarmonicGradientTemplate_zero]
    exact hL
  have P := (finite_analytic_mulvec_solve M dL (R:=fun _ => b) (fun _=>analyticAt_const)).continuousAt
  have C₀ := actual_time_coefficients_base_change_continuous.continuousAt.comp (continuousAt_id.prodMk P)
  have K : ContinuousAt (finiteGradientTimeSolve L X Z b) (0:ℝ×ℝ) := C₀
  have E : finiteGradientTimeSolve L X Z b 0 =
      (![0,0,ζ/sourceLeadingHarmonicMinor n c₁ c₂ y] : Fin 3→ℝ) := by
    unfold finiteGradientTimeSolve
    rw [show actualHarmonicGradientTemplate L X Z (0:ℝ×ℝ).1 (0:ℝ×ℝ).2 = L from by simp]
    have H := original_source_leading_third_time_coefficient n c₁ c₂ η ζ y hn hD
    funext i
    fin_cases i
    · simp [fromInverseGradientCoefficients]
    · simp [fromInverseGradientCoefficients]
    · exact H
  exact E ▸ K.tendsto

/-- At fixed finite gradients, the analytic extension of the physical
mixed template at ε=0 gives the first limit. The scaled RHS consists
of the actual projected temporal acceleration divided by ε only at
nonzero ε; its analytic extension W is kept explicit here. -/
theorem original_source_fixed_gradient_amplitude_limit
    (L X Z Q : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) (g : ℝ×ℝ)
    (W : ℝ→Fin 3→ℝ) (hW : ∀ i, AnalyticAt ℝ (fun ε=>W ε i) 0)
    (hM : (actualHarmonicGradientTemplate L X Z g.1 g.2).det≠0) :
    Tendsto (fun ε => fromInverseGradientCoefficients g
      ((materialMixedLaunchTemplate (actualHarmonicGradientTemplate L X Z g.1 g.2) Q s ε)⁻¹ *ᵥ W ε))
      (𝓝 (0:ℝ)) (𝓝 (finiteGradientTimeSolve L X Z (W 0) g)) := by
  let A := actualHarmonicGradientTemplate L X Z g.1 g.2
  have h2 : AnalyticAt ℝ (fun ε : ℝ=>ε^2) (0:ℝ) := analyticAt_id.pow 2
  have hd : AnalyticAt ℝ (fun ε : ℝ=>2*(1+ε^2*s)) 0 :=
    analyticAt_const.mul (analyticAt_const.add (h2.mul analyticAt_const))
  have hs : AnalyticAt ℝ (fun ε : ℝ=>ε^2/(2*(1+ε^2*s))) 0 := h2.div hd (by norm_num)
  have hA : AnalyticRows (materialMixedLaunchTemplate A Q s) 0 := by
    intro i j
    change AnalyticAt ℝ (fun ε : ℝ=>A i j-(ε^2/(2*(1+ε^2*s)))*Q i j) 0
    exact analyticAt_const.sub (hs.mul analyticAt_const)
  have hA0 : (materialMixedLaunchTemplate A Q s 0).det≠0 := by
    rw [materialMixedLaunchTemplate_zero]
    exact hM
  have P := (finite_analytic_mulvec_solve hA hA0 hW).continuousAt
  have K := actual_time_coefficients_base_change_continuous.continuousAt.comp
    (continuousAt_const.prodMk P : ContinuousAt (fun ε : ℝ => (g,
      (materialMixedLaunchTemplate A Q s ε)⁻¹ *ᵥ W ε)) 0)
  have R := K.tendsto
  change Tendsto
    (fun ε => fromInverseGradientCoefficients g ((materialMixedLaunchTemplate A Q s ε)⁻¹ *ᵥ W ε))
    (𝓝 (0:ℝ)) (𝓝 (fromInverseGradientCoefficients g ((materialMixedLaunchTemplate A Q s 0)⁻¹ *ᵥ W 0))) at R
  rwa [materialMixedLaunchTemplate_zero] at R

#print axioms original_source_leading_minor_exact
#print axioms original_source_leading_third_time_coefficient
#print axioms original_source_finite_gradient_time_limit
#print axioms original_source_fixed_gradient_amplitude_limit
end
end SAQG.Sections.Gravity.MaterialGramConnection
