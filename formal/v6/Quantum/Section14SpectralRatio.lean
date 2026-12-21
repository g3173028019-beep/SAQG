import Quantum.Section14Remainder
import Quantum.Section14SpectralSlope

/-! Lines 4251–4264: a uniform fourth-order remainder under the
actual guide/exposure spectral measure. A strictly positive measured
gap bounds all couplings in the same exposure. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
open Set Filter MeasureTheory
open scoped Topology
namespace SAQG.Quantum
open SAQG.Full.Dynamics

noncomputable def section14CompactSpectralNumerator (μ : Measure ℝ)
    (a b L x Δ : ℝ) : ℝ :=
  ∫ y, (x+y)⁻¹*(Real.sinc (section14CouplingAtMass a b L (x+y)*Δ/2))^2 ∂μ

theorem section14CompactSpectral_average_bound (μ : Measure ℝ)
    (a b L x Δ C : ℝ)
    (hab : 0 ≤ a*b) (hC : 0 ≤ C) (hΔ : C*|Δ|/2 ≤ 1)
    (hc : ∀ᵐ y ∂μ, 0 < x+y ∧ |section14CouplingAtMass a b L (x+y)| ≤ C)
    (h1 : Integrable (fun y => (x+y)⁻¹) μ)
    (h2 : Integrable (fun y => ((x+y)⁻¹)^2) μ) :
    let W := inverseGuideMoment μ 1 x
    let Q := ∫ y, (x+y)⁻¹*(section14CouplingAtMass a b L (x+y))^2 ∂μ
    |section14CompactSpectralNumerator μ a b L x Δ - (W-(Δ^2/12)*Q)| ≤
      (C/2)^4*|Δ|^4*W := by
  let w (y : ℝ) := (x+y)⁻¹
  let c (y : ℝ) := section14CouplingAtMass a b L (x+y)
  let bval (y : ℝ) := (Real.sinc (c y*Δ/2))^2
  let K := (C/2)^4*|Δ|^4
  have hW : inverseGuideMoment μ 1 x = ∫ y, w y ∂μ := by simp [inverseGuideMoment,w]
  have hci : Integrable (fun y => w y*(c y)^2) μ := by
    have hK := h2.const_mul (a*b*L^2/4)
    apply hK.congr
    filter_upwards [hc] with y hy
    unfold w c
    rw [section14CouplingAtMass_sq a b L (x+y) hab hy.1]
    field_simp [hy.1.ne'] <;> ring
  have hBmeas : Measurable bval := by
    unfold bval c section14CouplingAtMass
    fun_prop
  have hI : Integrable (fun y => w y*bval y) μ := by
    refine h1.mono' ((show Measurable w by unfold w; fun_prop).mul hBmeas).aestronglyMeasurable ?_
    filter_upwards [hc] with y hy
    have hs : |Real.sinc (c y*Δ/2)| ≤ 1 := Real.abs_sinc_le_one _
    have hBs : bval y ≤ 1 := by
      have hs' : |Real.sinc (c y*Δ/2)| ≤ |(1:ℝ)| := by simpa only [abs_one] using hs
      simpa only [bval,one_pow] using (sq_le_sq.mpr hs')
    have hw : 0 ≤ w y := inv_nonneg.mpr hy.1.le
    have hb0 : 0 ≤ bval y := by unfold bval; positivity
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw hb0)]
    exact mul_le_of_le_one_right hw hBs
  let E (y : ℝ) := w y*bval y-(w y-(Δ^2/12)*(w y*(c y)^2))
  have hEi : Integrable E μ := hI.sub (h1.sub (hci.const_mul _))
  have hEb : ∀ᵐ y ∂μ, |E y| ≤ K*w y := by
    filter_upwards [hc] with y hy
    have hw : 0 ≤ w y := inv_nonneg.mpr hy.1.le
    have hArg : |c y*Δ/2| ≤ C*|Δ|/2 := by
      rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy.2 (abs_nonneg _)) (by norm_num)
    have hb := section14Sinc_sq_fourthBound (c y*Δ/2) (hArg.trans hΔ)
    have hB : |bval y-(1-(Δ^2/12)*(c y)^2)| ≤ K := by
      have hEq : (c y*Δ/2)^2/3 = (Δ^2/12)*(c y)^2 := by ring
      rw [hEq] at hb
      refine hb.trans ?_
      have hP := pow_le_pow_left₀ (abs_nonneg (c y*Δ/2)) hArg 4
      unfold K
      convert hP using 1
      ring
    have he : E y = w y*(bval y-(1-(Δ^2/12)*(c y)^2)) := by unfold E; ring
    rw [he,abs_mul,abs_of_nonneg hw,mul_comm K]
    exact mul_le_mul_of_nonneg_left hB hw
  have hInt :
      (∫ y, E y ∂μ) =
        section14CompactSpectralNumerator μ a b L x Δ-
          (inverseGuideMoment μ 1 x-(Δ^2/12)*(∫ y, w y*(c y)^2 ∂μ)) := by
    unfold E section14CompactSpectralNumerator
    have e₁ := integral_sub hI (h1.sub (hci.const_mul (Δ^2/12)))
    have e₂ := integral_sub h1 (hci.const_mul (Δ^2/12))
    simp only [Pi.sub_apply] at e₁ e₂
    rw [e₁,e₂,integral_const_mul,hW] <;> rfl
  change |section14CompactSpectralNumerator μ a b L x Δ-
    (inverseGuideMoment μ 1 x-(Δ^2/12)*(∫ y, w y*(c y)^2 ∂μ))| ≤
      K*inverseGuideMoment μ 1 x
  rw [← hInt,hW]
  calc
    _ ≤ ∫ y, |E y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, K*w y ∂μ := integral_mono_ae hEi.abs (h1.const_mul _) hEb
    _ = _ := integral_const_mul _ _

theorem section14ActualSpectralRatio_fourthBound (P : Support ℝ)
    (M x a b L δ Δ : ℝ)
    (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 < M) (hδ : 0 < δ)
    (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2)
    (hF : 0 < section14ActualFspec P M x a b)
    (hΔ : |Δ| ≤ 1)
    (hΔc : (Real.sqrt (a*b)*|L|/(2*Real.sqrt (x+guideF P 0)))*|Δ|/2 ≤ 1) :
    let μ := section14ExposedGapLaw P a b δ hδ hg
    let C := Real.sqrt (a*b)*|L|/(2*Real.sqrt (x+guideF P 0))
    let raw := section14CompactSpectralNumerator μ a b L x Δ
    let W := inverseGuideMoment μ 1 x
    let f := -a*b*L^2*deriv (fun z => section14ActualFspec P M z a b) x /
      (48*section14ActualFspec P M x a b)
    |raw/W/(section14Sinhc Δ)^2-(1-(1/3+f)*Δ^2)| ≤
      ((C/2)^4+(1+(1/3+f))+(1/3)*(1/3+f))*|Δ|^4 := by
  let μ := section14ExposedGapLaw P a b δ hδ hg
  let d := x+guideF P 0
  let C := Real.sqrt (a*b)*|L|/(2*Real.sqrt d)
  let W := inverseGuideMoment μ 1 x
  let Q := ∫ y, (x+y)⁻¹*(section14CouplingAtMass a b L (x+y))^2 ∂μ
  let raw := section14CompactSpectralNumerator μ a b L x Δ
  let f := -a*b*L^2*deriv (fun z => section14ActualFspec P M z a b) x /
    (48*section14ActualFspec P M x a b)
  have hd : 0 < d := by unfold d; linarith [section14GuideEdge_pos P δ hδ hg]
  have hC : 0 ≤ C := by unfold C; positivity
  have hW : 0 < W := by
    have hK : 0 < M/(32*Real.pi^2) := by positivity
    have hh := section14ActualFspec_as_same_exposure P M x a b δ hx.le ha hb hδ hg
    change section14ActualFspec P M x a b = M/(32*Real.pi^2)*W at hh
    rw [hh] at hF
    exact pos_of_mul_pos_right hF hK.le
  have hQ : 0 ≤ Q := by
    unfold Q
    apply integral_nonneg_of_ae
    filter_upwards [section14ExposedGapLaw_support P a b δ hδ hg] with y hy
    have hy0 : 0 < x+y := by linarith
    positivity
  have hfc : f = Q/W/12 := by
    have hh := section14ActualFspec_weighted_coupling P M x a b L δ hx ha hb hδ hg hF
    change Q/W = _ at hh
    rw [hh]
    unfold f
    ring
  have hf : 0 ≤ f := by rw [hfc]; positivity
  have hA : ∀ᵐ y ∂μ, 0 < x+y ∧ |section14CouplingAtMass a b L (x+y)| ≤ C := by
    filter_upwards [section14ExposedGapLaw_support P a b δ hδ hg] with y hy
    have hy0 : 0 < x+y := by linarith
    refine ⟨hy0,?_⟩
    have hSQ : Real.sqrt d ≤ Real.sqrt (x+y) := Real.sqrt_le_sqrt (by unfold d; linarith)
    unfold section14CouplingAtMass C
    rw [abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (by positivity : 0<2*Real.sqrt (x+y))]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hSQ])
  have hI1 := section14ExposedGapLaw_reciprocal_integrable P x a b δ hδ hg hd 1
  have hI2 := section14ExposedGapLaw_reciprocal_integrable P x a b δ hδ hg hd 2
  simp only [pow_one] at hI1
  have hBd := section14CompactSpectral_average_bound μ a b L x Δ C (mul_nonneg ha hb) hC hΔc hA hI1 hI2
  change |raw-(W-(Δ^2/12)*Q)| ≤ (C/2)^4*|Δ|^4*W at hBd
  have hEq : raw/W-(1-f*Δ^2) = (raw-(W-(Δ^2/12)*Q))/W := by
    rw [hfc]
    field_simp [hW.ne'] <;> ring
  have hB : |raw/W-(1-f*Δ^2)| ≤ (C/2)^4*|Δ|^4 := by
    rw [hEq,abs_div,abs_of_pos hW]
    exact (div_le_iff₀ hW).2 hBd
  exact section14_ratio_fourthBound_from_average Δ (raw/W) f ((C/2)^4) hΔ hf (by positivity) hB

#print axioms section14CompactSpectral_average_bound
#print axioms section14ActualSpectralRatio_fourthBound
end SAQG.Quantum
