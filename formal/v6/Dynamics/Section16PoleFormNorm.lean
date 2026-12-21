import Dynamics.Section16PoleForm
import Dynamics.Section16PoleMeasure

/-! §16 continuum form norm. The gap gives genuine two-sided comparison
of the held displacement form with the direct sum of the constant
coordinate and weighted reserve. The unique splitting uses the already
verified infinite first moment, not a decomposed infinite cross-term. -/
namespace SAQG.Full.Dynamics.Section16PoleFormNorm
open MeasureTheory Set Filter SAQG.Quantum
open SAQG.Full.Dynamics.Section16PoleForm
open SAQG.Full.Dynamics.Section16PoleMeasure
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 950000

def squareMass (μ : Measure ℝ) (r : ℝ→ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal ((r s)^2) ∂μ

theorem squareMass_gap_bound (μ : Measure ℝ) (r : ℝ→ℝ) (δ : ℝ)
    (hd : 0<δ) (hμ : ∀ᵐ s ∂μ, δ≤s) (hr : Measurable r) :
    squareMass μ r≤ENNReal.ofReal (δ⁻¹)*weightedSquare μ r := by
  have hR : Measurable (fun s=>ENNReal.ofReal (s*(r s)^2)) := by fun_prop
  unfold squareMass weightedSquare
  rw [← lintegral_const_mul _ hR]
  apply lintegral_mono_ae
  filter_upwards [hμ] with s hs
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hd.le)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : 1≤δ⁻¹*s := by
    rw [inv_mul_eq_div,le_div_iff₀ hd,one_mul]
    exact hs
  calc
    (r s)^2 = 1*(r s)^2 := (one_mul _).symm
    _ ≤ (δ⁻¹*s)*(r s)^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = _ := mul_assoc _ _ _

theorem squareMass_sum_bound (μ : Measure ℝ) (r q : ℝ→ℝ)
    (hr : Measurable r) (hq : Measurable q) :
    squareMass μ (fun s=>r s+q s)≤2*(squareMass μ r+squareMass μ q) := by
  have hR : Measurable (fun s=>ENNReal.ofReal ((r s)^2)) := by fun_prop
  have hQ : Measurable (fun s=>ENNReal.ofReal ((q s)^2)) := by fun_prop
  have hRQ : Measurable (fun s=>ENNReal.ofReal ((r s)^2)+ENNReal.ofReal ((q s)^2)) := hR.add hQ
  unfold squareMass
  rw [← lintegral_add_left hR,← lintegral_const_mul _ hRQ]
  apply lintegral_mono
  intro s
  change ENNReal.ofReal ((r s+q s)^2)≤2*(ENNReal.ofReal ((r s)^2)+ENNReal.ofReal ((q s)^2))
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ))]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (r s-q s)])

theorem squareMass_const (μ : Measure ℝ) (h : ℝ) :
    squareMass μ (fun _=>h)=ENNReal.ofReal (h^2)*μ univ := lintegral_const _

theorem squareMass_neg (μ : Measure ℝ) (r : ℝ→ℝ) :
    squareMass μ (fun s=>-r s)=squareMass μ r := by simp only [squareMass,neg_sq]

theorem exact_form_norm_comparison (μ : Measure ℝ) (h δ : ℝ) (r : ℝ→ℝ)
    (hd : 0<δ) (hμ : ∀ᵐ s ∂μ, δ≤s) (hr : Measurable r) :
    let Y := fun s=>h+r s
    let H := ENNReal.ofReal (h^2)*μ univ
    let R := weightedSquare μ r
    let C := 3+2*ENNReal.ofReal (δ⁻¹)
    squareMass μ Y+R≤C*(H+R) ∧ H+R≤C*(squareMass μ Y+R) := by
  intro Y H R C
  let g := ENNReal.ofReal (δ⁻¹)
  have hC : C=3+2*g := rfl
  have h2 : (2:ℝ≥0∞)≤C := by
    rw [hC]
    exact (show (2:ℝ≥0∞)≤3 by norm_num).trans le_self_add
  have h1 : 2*g+1≤C := by rw [hC,add_comm 3]; exact add_le_add le_rfl (by norm_num)
  have hUpper0 := squareMass_sum_bound μ (fun _=>h) r measurable_const hr
  rw [squareMass_const] at hUpper0
  change squareMass μ Y≤2*(H+squareMass μ r) at hUpper0
  have hGap : squareMass μ r≤g*R := squareMass_gap_bound μ r δ hd hμ hr
  have hYY : Measurable Y := measurable_const.add hr
  have hLower0 := squareMass_sum_bound μ Y (fun s=>-r s) hYY hr.neg
  have hY : (fun s=>Y s+-r s)=(fun _ : ℝ=>h) := by
    funext s
    dsimp [Y]
    ring
  rw [hY,squareMass_const,squareMass_neg] at hLower0
  change H≤2*(squareMass μ Y+squareMass μ r) at hLower0
  have combine (X : ℝ≥0∞) : 2*(X+g*R)+R≤C*(X+R) := by
    calc
      _ = 2*X+(2*g+1)*R := by ring
      _ ≤ C*X+C*R := by gcongr
      _ = _ := (mul_add _ _ _).symm
  have hUpper1 : squareMass μ Y≤2*(H+g*R) := hUpper0.trans (by gcongr)
  have hLower1 : H≤2*(squareMass μ Y+g*R) := hLower0.trans (by gcongr)
  have hUpperR : squareMass μ Y+R≤2*(H+g*R)+R := by gcongr
  have hLowerR : H+R≤2*(squareMass μ Y+g*R)+R := by gcongr
  exact ⟨hUpperR.trans (combine H),hLowerR.trans (combine (squareMass μ Y))⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_pole_form_norm_comparison (S : SpectralPort ι) (x a b δ h : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (r : ℝ→ℝ) (hr : Measurable r) :
    let μ := (actualPoleMeasure S x a b δ hd hg).mu
    let Y := fun s=>h+r s
    let H := ENNReal.ofReal (h^2)*μ univ
    let R := weightedSquare μ r
    let C := 3+2*ENNReal.ofReal ((4*δ)⁻¹)
    squareMass μ Y+R≤C*(H+R) ∧ H+R≤C*(squareMass μ Y+R) :=
  exact_form_norm_comparison _ h (4*δ) r (by positivity)
    (actualPoleMeasure S x a b δ hd hg).gap hr

#print axioms exact_form_norm_comparison
#print axioms actual_pole_form_norm_comparison
end
end SAQG.Full.Dynamics.Section16PoleFormNorm
