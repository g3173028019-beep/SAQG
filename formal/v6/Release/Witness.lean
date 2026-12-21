import Release.Crossing
import Release.HilbertRelease
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! Non-vacuous sanity checks. A finite resolution with actual positive
measured production and a matching crossed line; plus a genuinely nonzero
norm subtraction on a Hilbert vector. These are not the continuum gravity
scattering predictions. -/
namespace SAQG.Release.Witness
open MeasureTheory Set Crossing

noncomputable def singleLine : ResolvedWeights where
  C j _ := if j=2 then 1 else 0
  D j _ := if j=4 then 6 else 0
  record _ := 1
  evenOnly := by
    intro j a h
    by_cases h' : j=2
    · subst j; exact False.elim (h ⟨1,by decide⟩)
    · simp [h']
  oppositeMin := by intro j a h; simp [show j ≠ 4 by omega]
  C_nonneg := by intro j a; split <;> norm_num
  D_nonneg := by intro j a; split <;> norm_num
  record_nonneg := by intro a; norm_num
  record_subchannel := by intro a; norm_num
  hardSum := by
    intro a
    exact ((hasSum_ite_eq 2 (1:ℝ)).summable.add
      (hasSum_ite_eq 4 (6:ℝ)).summable)
  equalWeighted := by
    intro a
    refine (hasSum_ite_eq 2 (6:ℝ)).summable.congr ?_
    intro j
    by_cases h : j=2
    · subst j; norm_num
    · simp [h]

theorem positive_line_weight (a : ℝ) : posAngular singleLine a = 6 := by
  unfold posAngular
  have HC : (fun j : ℕ => (j:ℝ)*((j:ℝ)+1)*singleLine.C j a) =
      fun j => if j=2 then (6:ℝ) else 0 := by
    funext j
    by_cases h : j=2
    · subst j; norm_num [singleLine]
    · simp [singleLine, h]
  have HD : (fun j : ℕ => ((↑j + 5) * (↑j + 6) - 21) * singleLine.D (j+5) a) =
      fun _ => (0:ℝ) := by
    funext j
    simp [singleLine, show j+5 ≠ 4 by omega]
  rw [HC, HD, tsum_ite_eq]
  simp

private theorem diracIntegrable (f : ℝ → ℝ) :
    IntegrableOn f (Ici (1/2:ℝ)) (Measure.dirac (1:ℝ)) := by
  apply (integrable_dirac (by simp)).integrableOn

noncomputable def model : HardData (Measure.dirac (1:ℝ)) where
  w := singleLine
  r := 1/2
  r_pos := by norm_num
  band := Ici (1/2)
  band_meas := measurableSet_Ici
  band_subset := subset_rfl
  remainder := 0
  realPos := diracIntegrable _
  spinFour := diracIntegrable _
  totalHard := diracIntegrable _
  production := diracIntegrable _
  hardNull := by
    have hm : (1:ℝ) ∈ Ici (1/2:ℝ) := by norm_num
    rw [setIntegral_dirac, setIntegral_dirac, ite_eq_left hm, ite_eq_left hm]
    unfold positiveDensity spinFourDensity
    rw [positive_line_weight]
    simp [singleLine]

theorem model_positive_record : 0 < model.Brec := by
  unfold HardData.Brec
  change 0 < ∫ a in Ici (1/2:ℝ), recordDensity singleLine (Ici (1/2:ℝ)) a ∂Measure.dirac (1:ℝ)
  have hm : (1:ℝ) ∈ Ici (1/2:ℝ) := by norm_num
  rw [setIntegral_dirac, ite_eq_left hm]
  unfold recordDensity
  rw [indicator_of_mem hm]
  exact div_pos (by norm_num [singleLine]) (by norm_num [massDen, Real.pi_pos])

open Hilbert

theorem nontrivial_hilbert_norm_change :
    (incidentNorm (1/2) (1:ℂ) ((0, 1) : ℂ × ℂ)) = 1/2 := by
  norm_num [incidentNorm, baseNormSq, overlap, RCLike.inner_apply, Complex.norm_real]

#print axioms positive_line_weight
#print axioms model_positive_record
#print axioms nontrivial_hilbert_norm_change
end SAQG.Release.Witness
