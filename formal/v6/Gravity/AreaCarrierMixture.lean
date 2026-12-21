import Gravity.AreaCarrierStrength

/-! Original §26 lines 7450–7470. The material stress entries are
summed first, and the variance identity is derived from centered
moments, not inserted as the curvature readout. -/
open Matrix
open scoped Matrix
noncomputable section
namespace SAQG.Gravity.AreaCarrier
set_option maxHeartbeats 1400000

variable {I : Type*} [Fintype I]

def carrierSum (r : I→ℝ) : ℝ := ∑ i,r i
def carrierWeight (r : I→ℝ) (i : I) : ℝ := r i/carrierSum r
def carrierMoment (w f : I→ℝ) : ℝ := ∑ i,w i*f i
def carrierVariance (w f : I→ℝ) : ℝ :=
  ∑ i,w i*(f i-carrierMoment w f)^2

theorem carrier_weight_sum (r : I→ℝ) (hr : carrierSum r≠0) :
    (∑ i,carrierWeight r i)=1 := by
  unfold carrierWeight
  rw [←Finset.sum_div]
  exact div_self hr

theorem centered_carrier_variance_identity (w f : I→ℝ) (hw : (∑ i,w i)=1) :
    carrierVariance w f=carrierMoment w (fun i => (f i)^2)-(carrierMoment w f)^2 := by
  let m := carrierMoment w f
  have hAt (i : I) : w i*(f i-m)^2 = w i*(f i)^2-(2*m)*(w i*f i)+m^2*w i := by ring
  unfold carrierVariance
  change (∑ i,w i*(f i-m)^2)=carrierMoment w (fun i => (f i)^2)-m^2
  simp_rw [hAt,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [hw]
  change carrierMoment w (fun i => (f i)^2)-2*m*m+m^2*1=_
  ring

theorem centered_carrier_variance_nonneg (w f : I→ℝ) (hw : ∀ i,0≤w i) :
    0≤carrierVariance w f :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))

private theorem actual_carrier_moment (r f : I→ℝ) (hr : carrierSum r≠0) :
    carrierSum r*carrierMoment (carrierWeight r) f=∑ i,r i*f i := by
  simp only [carrierMoment,carrierWeight,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

def mixtureCurrent (r b : I→ℝ) : ℝ := ∑ i,r i*b i
def mixturePressure (r b c : I→ℝ) : ℝ := ∑ i,r i*((b i)^2-(c i)^2)
def mixtureCountWeight (r c : I→ℝ) : ℝ := ∑ i,r i*c i

theorem actual_mixture_tensor_entries (r b c : I→ℝ) :
    (∑ i,axialStressCov (r i) (r i*b i) (r i*((b i)^2-(c i)^2))) =
      axialStressCov (carrierSum r) (mixtureCurrent r b) (mixturePressure r b c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axialStressCov,carrierSum,mixtureCurrent,mixturePressure,Matrix.sum_apply,Finset.sum_neg_distrib]

theorem actual_mixture_stress_determinant (r b c : I→ℝ) (hr : carrierSum r≠0) :
    let ρ := carrierSum r
    let w := carrierWeight r
    (mixtureCurrent r b)^2-ρ*mixturePressure r b c=
      ρ^2*(carrierMoment w (fun i => (c i)^2)-carrierVariance w b) ∧
    (mixtureCurrent r b)^2-ρ*mixturePressure r b c=
      (mixtureCountWeight r c)^2+ρ^2*(carrierVariance w c-carrierVariance w b) := by
  intro ρ w
  have hW : (∑ i,w i)=1 := carrier_weight_sum r hr
  have hJ : mixtureCurrent r b=ρ*carrierMoment w b := (actual_carrier_moment r b hr).symm
  have hT : mixtureCountWeight r c=ρ*carrierMoment w c := (actual_carrier_moment r c hr).symm
  have hb : (∑ i,r i*(b i)^2)=ρ*carrierMoment w (fun i => (b i)^2) :=
    (actual_carrier_moment r (fun i => (b i)^2) hr).symm
  have hc : (∑ i,r i*(c i)^2)=ρ*carrierMoment w (fun i => (c i)^2) :=
    (actual_carrier_moment r (fun i => (c i)^2) hr).symm
  have hP : mixturePressure r b c=
      ρ*carrierMoment w (fun i => (b i)^2)-ρ*carrierMoment w (fun i => (c i)^2) := by
    simp only [mixturePressure,mul_sub,Finset.sum_sub_distrib,hb,hc]
  constructor
  · rw [hJ,hP,centered_carrier_variance_identity w b hW]
    ring
  · rw [hJ,hP,hT,centered_carrier_variance_identity w b hW,centered_carrier_variance_identity w c hW]
    ring

theorem original_actual_coplanar_mixture_curvature (F : ℝ) (hF : F≠0)
    (Ric other : Cov4) (r b c : I→ℝ) (hr : carrierSum r≠0)
    (h : sourceMetricLaw F Ric
      (∑ i,axialStressCov (r i) (r i*b i) (r i*((b i)^2-(c i)^2))) other) :
    let ρ := carrierSum r
    let w := carrierWeight r
    let R := reducedRicci F Ric other
    let T := (2*F)^2*(screenRicciRead R ^2-nullPlusRead R*nullMinusRead R)
    T=ρ^2*(carrierMoment w (fun i => (c i)^2)-carrierVariance w b) ∧
    T=(mixtureCountWeight r c)^2+ρ^2*(carrierVariance w c-carrierVariance w b) := by
  intro ρ w R T
  rw [actual_mixture_tensor_entries] at h
  obtain ⟨hK,hP,hM,_⟩ := actual_ribbon_curvature_readings F hF Ric other _ _ _ h
  have hT : T=(mixtureCurrent r b)^2-ρ*mixturePressure r b c :=
    actual_curvature_determinant_elimination F _ _ _ _ _ _ hF hK hP hM
  rw [hT]
  exact actual_mixture_stress_determinant r b c hr

theorem mixture_variance_bias_sign (ρ τ wb wc D : ℝ) (hρ : 0<ρ)
    (hD : D=τ^2+ρ^2*(wc-wb)) :
    (D>τ^2 ↔ wc>wb) ∧ (D<τ^2 ↔ wc<wb) ∧ (D=τ^2 ↔ wc=wb) := by
  have hp : 0<ρ^2 := sq_pos_of_pos hρ
  rw [hD]
  constructor
  · change τ^2 < τ^2+ρ^2*(wc-wb) ↔ wb<wc
    constructor
    · intro h
      exact sub_pos.mp ((mul_pos_iff_of_pos_left hp).mp (by linarith))
    · intro h
      have hh := mul_pos hp (sub_pos.mpr h)
      linarith
  · constructor
    · constructor
      · intro h
        by_contra! hbad
        have hh := mul_nonneg hp.le (sub_nonneg.mpr hbad)
        linarith
      · intro h
        have hh := mul_neg_of_pos_of_neg hp (sub_neg.mpr h)
        linarith
    · rw [add_eq_left,mul_eq_zero,or_iff_right hp.ne',sub_eq_zero]

theorem actual_unresolved_ribbon_histories_have_degenerate_tensor :
    let b : Fin 2→ℝ := ![-1/8,1/8]
    let c : Fin 2→ℝ := ![3/8,5/8]
    let r := fun _ : Fin 2 => (1:ℝ)
    (∀ i, 0<c i ∧ -1<b i-c i ∧ b i+c i<1) ∧
      c 0≠c 1 ∧ b 0≠b 1 ∧
      (∑ i,axialStressCov (r i) (r i*b i) (r i*((b i)^2-(c i)^2))) =
        axialStressCov 2 0 (-1/2) := by
  intro b c r
  rw [actual_mixture_tensor_entries]
  constructor
  · intro i
    fin_cases i <;> norm_num [b,c]
  · norm_num [b,c,r,carrierSum,mixtureCurrent,mixturePressure,Fin.sum_univ_two]

#print axioms carrier_weight_sum
#print axioms centered_carrier_variance_identity
#print axioms centered_carrier_variance_nonneg
#print axioms actual_mixture_tensor_entries
#print axioms actual_mixture_stress_determinant
#print axioms original_actual_coplanar_mixture_curvature
#print axioms mixture_variance_bias_sign
#print axioms actual_unresolved_ribbon_histories_have_degenerate_tensor
end SAQG.Gravity.AreaCarrier
