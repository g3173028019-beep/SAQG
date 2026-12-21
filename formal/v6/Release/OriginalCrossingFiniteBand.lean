import Release.OriginalHardTransfer

/-! Original §34, finite-energy consequence of actual transfer
crossing. All nonhard terms stay in the residual derivative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open MeasureTheory Set Filter
open scoped Topology
namespace SAQG.Release.OriginalHardTransfer
open SAQG.Release.Crossing SAQG.Release.Angular

def literalReducedZeroEnergyTransfer (f : ℝ→ℝ→ℝ) (t : ℝ) : ℝ := f t (-t)

theorem original_zero_energy_crossing_derivative_zero
    (f : ℝ→ℝ→ℝ) (d : ℝ)
    (cross : ∀ᶠ t in 𝓝 (0:ℝ),f t (-t)=f (-t) t)
    (h : HasDerivAt (literalReducedZeroEnergyTransfer f) d 0) : d=0 := by
  have R : HasDerivAt (fun t : ℝ=> -t) (-1) 0 := (hasDerivAt_id (0:ℝ)).neg
  have V : HasDerivAt (literalReducedZeroEnergyTransfer f) d (- (0:ℝ)) := by
    simpa only [neg_zero] using h
  have J := V.comp 0 R
  have Q : (literalReducedZeroEnergyTransfer f) =ᶠ[𝓝 0]
      literalReducedZeroEnergyTransfer f ∘ (fun t=> -t) := by
    filter_upwards [cross] with t ht
    simpa only [literalReducedZeroEnergyTransfer,Function.comp_apply,neg_neg] using ht
  have hEq := h.unique (J.congr_of_eventuallyEq Q)
  linarith

theorem original_crossing_signed_hard_null {μ : Measure ℝ} {w : ResolvedWeights} {r : ℝ}
    (P : TransferDomination μ w r) (F : ℝ→ℝ→ℝ) (residual : ℝ→ℝ) (δ : ℝ)
    (cross : ∀ᶠ t in 𝓝 (0:ℝ), F t (-t)=F (-t) t)
    (split : literalReducedZeroEnergyTransfer F =ᶠ[𝓝 0]
      (fun t=>actualHardTransfer (μ:=μ) w r t+residual t))
    (hR : HasDerivAt residual δ 0) :
    (∫ a in Ici r,signedAngular w a/massDen 6 a ∂μ) = -δ := by
  have K := (original_hard_transfer_signed_moment P).2.1
  have h := (K.fun_add hR).congr_of_eventuallyEq split
  linarith [original_zero_energy_crossing_derivative_zero F _ cross h]

private theorem strongMeasurable_hard_record (w : ResolvedWeights) (recordMeas : Measurable w.record)
    (B : Set ℝ) (hB : MeasurableSet B) (k : ℕ) :
    Measurable (fun a=>B.indicator w.record a/massDen k a) :=
  (recordMeas.indicator hB).div (by
    change Measurable (fun a : ℝ=>Real.pi*a^k)
    exact measurable_const.mul (measurable_id.pow_const k))

theorem original_actual_hard_positive_moments_integrable
    {μ : Measure ℝ} {w : ResolvedWeights} {r : ℝ} (P : TransferDomination μ w r)
    (recordMeas : Measurable w.record) (B : Set ℝ) (hB : MeasurableSet B) :
    IntegrableOn (spinFourDensity w) (Ici r) μ ∧ IntegrableOn (positiveDensity w) (Ici r) μ ∧
      IntegrableOn (recordDensity w B) (Ici r) μ := by
  let d4 := spinFourDensity w
  let s₀ := fun a=>signedAngular w a/massDen 6 a
  let z := totalHardDensity w
  have aE : ∀ᵐ a ∂(μ.restrict (Ici r)),a∈Ici r := ae_restrict_mem measurableSet_Ici
  have fourMeas : Measurable d4 := (P.D_meas 4).div (by unfold massDen; fun_prop)
  have record' : Measurable (recordDensity w B) := strongMeasurable_hard_record w recordMeas B hB 6
  have K := original_hard_transfer_signed_moment P
  have fourPt (a : ℝ) (ha : a∈Ici r) : ‖d4 a‖≤z a/r := by
    have a0 := P.r_pos.trans_le ha
    have den : 0<massDen 5 a := mul_pos Real.pi_pos (pow_pos a0 _)
    have dd : massDen 6 a=massDen 5 a*a := by unfold massDen; rw [pow_succ,mul_assoc]
    unfold d4 spinFourDensity z totalHardDensity
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (w.D_nonneg _ _) (by exact mul_nonneg Real.pi_pos.le (pow_nonneg a0.le _))),
      dd,←div_div]
    exact (div_le_div_of_nonneg_left (div_nonneg (w.D_nonneg _ _) den.le) P.r_pos ha).trans
      ((div_le_div_iff_of_pos_right P.r_pos).2
        ((div_le_div_iff_of_pos_right den).2 (totalWeight_ge_spinFour w a)))
  have d4I : IntegrableOn d4 (Ici r) μ :=
    (P.zeroth.div_const r).mono' fourMeas.aestronglyMeasurable (aE.mono fourPt)
  have split (a : ℝ) (ha : a∈Ici r) :
      positiveDensity w a=s₀ a+d4 a := by
    have H : Summable (fun j : ℕ=>((j:ℝ)*((j:ℝ)+1)-21)*w.D j a) := K.2.2 a ha
    simp only [s₀,d4,signedAngular_split w a H,sub_div,positiveDensity,spinFourDensity,sub_add_cancel]
  have pI : IntegrableOn (positiveDensity w) (Ici r) μ :=
    (K.1.add d4I).congr (aE.mono (fun a ha=>(split a ha).symm))
  have recPt (a : ℝ) (ha : a∈Ici r) : ‖recordDensity w B a‖≤positiveDensity w a/6 := by
    have den : 0<massDen 6 a := mul_pos Real.pi_pos (pow_pos (P.r_pos.trans_le ha) _)
    have C : 6*B.indicator w.record a≤posAngular w a := by
      by_cases H : a∈B
      · rw [indicator_of_mem H]
        exact positiveAngular_ge_record w a
      · rw [indicator_of_notMem H,mul_zero]
        exact (mul_nonneg (by norm_num) (w.record_nonneg _)).trans (positiveAngular_ge_record w a)
    have C0 : 0≤B.indicator w.record a := by
      by_cases H : a∈B
      · simpa [H] using w.record_nonneg a
      · simp [H]
    unfold recordDensity positiveDensity
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg C0 den.le),le_div_iff₀ (by norm_num : (0:ℝ)<6)]
    rw [mul_comm,←mul_div_assoc]
    exact (div_le_div_iff_of_pos_right den).2 C
  exact ⟨d4I,pI,(pI.div_const 6).mono' record'.aestronglyMeasurable (aE.mono recPt)⟩

/-- The source's measured finite-energy inequality is now a
consequence of actual reduced crossing and the analyzed hard
integral; the independent prepared coherent record is still an input. -/
theorem original_actual_crossing_finite_band
    {μ : Measure ℝ} {w : ResolvedWeights} {r : ℝ} (P : TransferDomination μ w r)
    (recordMeas : Measurable w.record) (B : Set ℝ) (hB : MeasurableSet B) (Br : B⊆Ici r)
    (F : ℝ→ℝ→ℝ) (residual : ℝ→ℝ) (δ S : ℝ) (hS : r<S)
    (cross : ∀ᶠ t in 𝓝 (0:ℝ),F t (-t)=F (-t) t)
    (split : literalReducedZeroEnergyTransfer F =ᶠ[𝓝 0]
      (fun t=>actualHardTransfer (μ:=μ) w r t+residual t))
    (hR : HasDerivAt residual δ 0) :
    (∫ a in Icc r S,spinFourDensity w a ∂μ) ≥
      6*(∫ a in Ici r,recordDensity w B a ∂μ)-|δ|-
        (∫ a in Ici r,totalHardDensity w a ∂μ)/S := by
  obtain ⟨four,pos,rec⟩ := original_actual_hard_positive_moments_integrable P recordMeas B hB
  have hnull := original_crossing_signed_hard_null P F residual δ cross split hR
  have splitI : (∫ a in Ici r,positiveDensity w a ∂μ)-(∫ a in Ici r,spinFourDensity w a ∂μ)=-δ := by
    rw [←integral_sub pos four,←hnull]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=μ) (measurableSet_Ici (a:=r))] with a ha
    have hD := (original_hard_transfer_signed_moment P).2.2 a ha
    simp only [positiveDensity,spinFourDensity,signedAngular_split w a hD,sub_div]
  let data : HardData μ := ⟨w,r,P.r_pos,B,hB,Br,-δ,pos,four,P.zeroth,rec,splitI⟩
  simpa only [data,HardData.Brec,HardData.Ar,abs_neg] using finite_band_requirement data S hS

#print axioms original_zero_energy_crossing_derivative_zero
#print axioms original_crossing_signed_hard_null
#print axioms original_actual_hard_positive_moments_integrable
#print axioms original_actual_crossing_finite_band
end SAQG.Release.OriginalHardTransfer
