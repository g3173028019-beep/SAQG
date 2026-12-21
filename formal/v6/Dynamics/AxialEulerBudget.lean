import Dynamics.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! §24 a positive kinetic square and the original Euler-subtracted
axial cut, with the unsuppressed static inertia moment retained. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SAQG.Full.Dynamics.AxialWindow

variable {ι : Type*} [Fintype ι]

def localKinetic (F : ℝ) (W : ι→ℝ) (h : ℝ) (q : ι→ℝ) :=
  F*h^2+∑ i, ((q i)^2+2*W i*h*q i)

theorem original_axial_kinetic_square (F : ℝ) (W : ι→ℝ) (h : ℝ) (q : ι→ℝ) :
    localKinetic F W h q = (F-∑ i, (W i)^2)*h^2+∑ i, (q i+W i*h)^2 := by
  unfold localKinetic
  rw [sub_mul, Finset.sum_mul]
  have e (i : ι) : (q i+W i*h)^2=((q i)^2+2*W i*h*q i)+(W i)^2*h^2 := by ring
  simp_rw [e,Finset.sum_add_distrib]
  ring

theorem original_axial_available_weight (F : ℝ) (W : ι→ℝ) :
    (∀ h q, 0≤localKinetic F W h q) ↔ (∑ i, (W i)^2)≤F := by
  constructor
  · intro hp
    have hh := hp 1 (fun i => -W i)
    rw [original_axial_kinetic_square] at hh
    simpa using hh
  · intro h h' q
    rw [original_axial_kinetic_square]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def eulerSubtractedAxial (μ : Measure ℝ) (z : ℝ) : ℝ :=
  z*(∫ s, s/(s+z) ∂μ)-z*(∫ _ : ℝ, (1:ℝ) ∂μ)

theorem original_axial_cut_zero_slope (μ : Measure ℝ) [IsFiniteMeasure μ]
    (δ : ℝ) (hδ : 0<δ) (hSupport : ∀ᵐ s ∂μ, δ≤s) :
    HasDerivWithinAt (eulerSubtractedAxial μ) 0 (Ioi 0) 0 := by
  have hz₀ : eulerSubtractedAxial μ 0=0 := by simp [eulerSubtractedAxial]
  rw [hasDerivWithinAt_iff_tendsto_slope' (by norm_num : (0:ℝ)∉Ioi 0)]
  have hbound (z : ℝ) (hz : 0<z) :
      ‖(∫ s, s/(s+z) ∂μ)-(∫ _ : ℝ,(1:ℝ) ∂μ)‖ ≤ (z/δ)*μ.real univ := by
    have hmeas : Measurable (fun s : ℝ => s/(s+z)-1) := by fun_prop
    have hba : ∀ᵐ s ∂μ, ‖s/(s+z)-1‖≤z/δ := by
      filter_upwards [hSupport] with s hs
      have hsp : 0<s+z := by linarith
      have ee : s/(s+z)-1=-(z/(s+z)) := by field_simp [hsp.ne']; ring
      rw [ee,norm_neg,Real.norm_eq_abs,abs_of_pos (div_pos hz hsp)]
      exact div_le_div_iff_of_pos_left hz hsp hδ |>.2 (by linarith)
    have hD : Integrable (fun s : ℝ => s/(s+z)-1) μ :=
      (integrable_const (z/δ)).mono' hmeas.aestronglyMeasurable hba
    have hS : Integrable (fun s : ℝ => s/(s+z)) μ := by
      convert hD.add (integrable_const (1:ℝ)) using 1
      funext s
      change s/(s+z) = (s/(s+z)-1)+1
      ring
    rw [← integral_sub hS (integrable_const (1:ℝ))]
    exact norm_integral_le_of_norm_le_const hba
  have hlim : Tendsto (fun z => (∫ s, s/(s+z) ∂μ)-(∫ _ : ℝ,(1:ℝ) ∂μ))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm'
    · have he : ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
      exact he.mono fun z hz => hbound z hz
    · have hc : Continuous (fun z : ℝ => (z/δ)*μ.real univ) := by fun_prop
      have h := (hc.continuousAt (x:=0)).continuousWithinAt (s:=Ioi (0:ℝ))
      change Tendsto _ (𝓝[>] (0:ℝ)) _ at h
      simpa using h
  refine hlim.congr' ?_
  have he : ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  filter_upwards [he] with z hz
  rw [slope_def_field,hz₀,sub_zero]
  unfold eulerSubtractedAxial
  field_simp [(show 0<z from hz).ne']
  ring

#print axioms original_axial_kinetic_square
#print axioms original_axial_available_weight
#print axioms original_axial_cut_zero_slope
end SAQG.Full.Dynamics.AxialWindow
