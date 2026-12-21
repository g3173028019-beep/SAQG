import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-! The finite-bin elimination and the continuum-domain split of §16.
The proof uses positive squared frequencies, not independent sign
channels. In the continuum the single constant coordinate is unique
because the same measure has infinite first frequency moment. -/
namespace SAQG.Full.Dynamics.Section16PoleForm
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 950000

variable {ι : Type*} [Fintype ι]

def binTotal (w : ι→ℝ) := ∑ i, w i
def binAverage (w Y : ι→ℝ) := (∑ i, w i*Y i)/binTotal w
def binCost (w Y : ι→ℝ) (h : ℝ) := ∑ i, w i*(Y i-h)^2

theorem finite_bins_complete_square (w Y : ι→ℝ) (h : ℝ) (hW : 0<binTotal w) :
    binCost w Y h=binCost w Y (binAverage w Y)+binTotal w*(h-binAverage w Y)^2 := by
  let A := binAverage w Y
  have hC : ∑ i, w i*(Y i-A)=0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul]
    change (∑ i, w i*Y i)-binTotal w*A = 0
    dsimp [A,binAverage]
    field_simp [hW.ne']
    ring
  have H (i : ι) : w i*(Y i-h)^2 =
      w i*(Y i-A)^2+w i*(h-A)^2-2*(h-A)*(w i*(Y i-A)) := by ring
  unfold binCost
  simp_rw [H]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hC]
  dsimp only [A,binTotal]
  ring

theorem finite_bins_zero_mode (w Y : ι→ℝ) (hw : ∀ i, 0<w i) :
    binCost w Y (binAverage w Y)=0 ↔ ∃ h : ℝ, ∀ i, Y i=h := by
  constructor
  · intro hz
    refine ⟨binAverage w Y,fun i=>?_⟩
    have h : w i*(Y i-binAverage w Y)^2=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (hw j).le (sq_nonneg _))).1 hz i
        (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (hw i).ne'))
  · rintro ⟨h,hY⟩
    by_cases hW : binTotal w=0
    · have hn (i : ι) : 0≤w i := (hw i).le
      have hz (i : ι) : w i=0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>hn i)).1 hW i (Finset.mem_univ i)
      simp only [binCost,hz,zero_mul,Finset.sum_const_zero]
    · have hA : binAverage w Y=h := by
        unfold binAverage
        simp_rw [hY,← Finset.sum_mul]
        change binTotal w*h/binTotal w=h
        field_simp [hW]
      simp only [hA,binCost,hY,sub_self,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,
        Finset.sum_const_zero]

def weightedSquare (μ : Measure ℝ) (r : ℝ→ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (s*(r s)^2) ∂μ

theorem weighted_difference_finite (μ : Measure ℝ) (r q : ℝ→ℝ)
    (hμ : ∀ᵐ s ∂μ, 0≤s) (hr : Measurable r) (hq : Measurable q)
    (hR : weightedSquare μ r<∞) (hQ : weightedSquare μ q<∞) :
    weightedSquare μ (fun s=>r s-q s)<∞ := by
  let F : ℝ→ℝ≥0∞ := fun s=>ENNReal.ofReal (s*(r s)^2)
  let G : ℝ→ℝ≥0∞ := fun s=>ENNReal.ofReal (s*(q s)^2)
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have H : weightedSquare μ (fun s=>r s-q s) ≤
      ∫⁻ s, (2:ℝ≥0∞)*F s+2*G s ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hμ] with s hs
    have hI := mul_le_mul_of_nonneg_left
      (show (r s-q s)^2≤2*(r s)^2+2*(q s)^2 by nlinarith [sq_nonneg (r s+q s)]) hs
    have H := ENNReal.ofReal_le_ofReal hI
    convert H using 1
    unfold F G
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),
      ← ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [lintegral_add_left (hF.const_mul 2),lintegral_const_mul _ hF,lintegral_const_mul _ hG] at H
  exact H.trans_lt (ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (by norm_num) hR,ENNReal.mul_lt_top (by norm_num) hQ⟩)

theorem continuum_constant_coordinate_unique (μ : Measure ℝ) (h k : ℝ) (r q : ℝ→ℝ)
    (hμ : ∀ᵐ s ∂μ, 0≤s) (hr : Measurable r) (hq : Measurable q)
    (hR : weightedSquare μ r<∞) (hQ : weightedSquare μ q<∞)
    (hInf : (∫⁻ s, ENNReal.ofReal s ∂μ)=∞)
    (hY : ∀ᵐ s ∂μ, h+r s=k+q s) : h=k := by
  by_contra hne
  have hc : 0<(k-h)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
  have hF := weighted_difference_finite μ r q hμ hr hq hR hQ
  have hC : weightedSquare μ (fun s=>r s-q s) =
      ∫⁻ s, ENNReal.ofReal ((k-h)^2)*ENNReal.ofReal s ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hY] with s hs
    have h₁ : r s-q s=k-h := by linarith
    change ENNReal.ofReal (s*(r s-q s)^2)=_
    rw [h₁,mul_comm,ENNReal.ofReal_mul hc.le]
  rw [hC,lintegral_const_mul _ ENNReal.measurable_ofReal,hInf,
    ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hF
  exact (lt_irrefl _) hF

#print axioms finite_bins_complete_square
#print axioms finite_bins_zero_mode
#print axioms continuum_constant_coordinate_unique
end
end SAQG.Full.Dynamics.Section16PoleForm
