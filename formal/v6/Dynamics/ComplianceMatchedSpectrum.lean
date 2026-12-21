import Dynamics.ComplianceRigid
import Dynamics.MixedPairSign

/-! Actual rightmost §20 comparison of dispersively prescribed response
kernels at the same zero-frequency guide-work calibration. No change of
load weights, form factor, or bare Einstein response is inserted. -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace SAQG.Full.Dynamics.ComplianceCone

def feynmanExposure : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
private instance : IsProbabilityMeasure feynmanExposure :=
  ⟨by rw [feynmanExposure,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.ofReal_one]⟩

def shiftedPairMoment (z ξ : ℝ) := ξ*(1-ξ)*z

private theorem feynman_ae_shift_pos (z : ℝ) (hz : 0 < z) :
    ∀ᵐ ξ ∂feynmanExposure, 0 < shiftedPairMoment z ξ := by
  have hI : feynmanExposure (Ioo (0:ℝ) 1)ᶜ = 0 := by
    rw [feynmanExposure,Measure.restrict_apply measurableSet_Ioo.compl]
    have e : (Ioo (0:ℝ) 1)ᶜ ∩ Ioc 0 1 = {1} := by
      ext t
      simp only [mem_inter_iff,mem_compl_iff,mem_Ioo,mem_Ioc,mem_singleton_iff]
      constructor
      · rintro ⟨h,hl,hr⟩
        apply le_antisymm hr
        by_contra! hh
        exact h ⟨hl,hh⟩
      · rintro rfl
        norm_num
    rw [e,measure_singleton]
  have hmem : ∀ᵐ ξ ∂feynmanExposure, ξ ∈ Ioo (0:ℝ) 1 :=
    (ae_iff).2 hI
  filter_upwards [hmem] with ξ hx
  exact mul_pos (mul_pos hx.1 (sub_pos.2 hx.2)) hz

def bareMovingResponse {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (gap : Ω → ℝ) (M a b z : ℝ) :=
  pairCM M*z*(∫ ξ, (∫ q, rectangleCompliance a b (gap q+shiftedPairMoment z ξ) ∂ν) ∂feynmanExposure)

def bareMatchedRigidResponse (M a b r z : ℝ) :=
  pairCM M*z*(∫ ξ, rectangleCompliance a b (r+shiftedPairMoment z ξ) ∂feynmanExposure)

theorem actual_prescribed_moving_kernel_lt_rigid
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (gap : Ω → ℝ) (M a b r z : ℝ) (hM : 0 < M) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hz : 0 < z)
    (hp : ∀ᵐ q ∂ν, 0 < gap q) (hspread : ν {q | gap q ≠ r} ≠ 0)
    (hI : Integrable (fun q => rectangleCompliance a b (gap q)) ν)
    (hShift : ∀ v > 0, Integrable (fun q => rectangleCompliance a b (gap q+v)) ν)
    (hmatch : (∫ q, rectangleCompliance a b (gap q) ∂ν) = rectangleCompliance a b r)
    (hMix : Integrable (fun ξ => ∫ q, rectangleCompliance a b (gap q+shiftedPairMoment z ξ) ∂ν)
      feynmanExposure)
    (hRig : Integrable (fun ξ => rectangleCompliance a b (r+shiftedPairMoment z ξ)) feynmanExposure) :
    bareMovingResponse ν gap M a b z < bareMatchedRigidResponse M a b r z := by
  let u := fun ξ => ∫ q, rectangleCompliance a b (gap q+shiftedPairMoment z ξ) ∂ν
  let w := fun ξ => rectangleCompliance a b (r+shiftedPairMoment z ξ)
  have hP : ∀ᵐ ξ ∂feynmanExposure, 0 < w ξ - u ξ := by
    filter_upwards [feynman_ae_shift_pos z hz] with ξ hξ
    exact sub_pos.2 (actual_rectangle_shifted_compliance_at_same_strength ν a b ha hb
      gap r (shiftedPairMoment z ξ) hr hξ hp hspread hI (hShift _ hξ) hmatch)
  have hSet : Function.support (fun ξ => w ξ-u ξ) =ᵐ[feynmanExposure] univ := by
    filter_upwards [hP] with ξ h
    exact iff_true_intro h.ne'
  have hW : 0 < ∫ ξ, w ξ-u ξ ∂feynmanExposure := by
    rw [integral_pos_iff_support_of_nonneg_ae (hP.mono (fun _ h => h.le))
      (hRig.sub hMix), measure_congr hSet, measure_univ]
    exact zero_lt_one
  rw [integral_sub hRig hMix] at hW
  exact mul_lt_mul_of_pos_left (sub_pos.1 hW) (mul_pos (pairCM_pos M hM) hz)

#print axioms actual_prescribed_moving_kernel_lt_rigid

end SAQG.Full.Dynamics.ComplianceCone
