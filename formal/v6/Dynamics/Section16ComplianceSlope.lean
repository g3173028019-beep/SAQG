import Dynamics.Section16IntegratedOrder
import Dynamics.Section16SpacelikeTaylor
import Dynamics.DoubleArmGuide

/-! The §16 moving compliance comparison uses the physical guide's
CDF with the same rectangular exposures. It is not the coincident
rigid body and admits no independent frozen spectral parameters. -/
namespace SAQG.Full.Dynamics.Section16ComplianceSlope
open Set Filter MeasureTheory SAQG.Quantum
open Section16IntegratedOrder Section16SpacelikeTaylor DoubleArm
open scoped Topology
noncomputable section
set_option maxHeartbeats 1450000

variable {ι : Type*} [Fintype ι]

def complianceGuide (S : SpectralPort ι) (δ a b : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) : Measure ℝ :=
  doubleGuideMeasure S.dynamics a b δ hd (S.dynamics_gap δ hg)

private theorem complianceGuide_finite (S : SpectralPort ι) (δ a b : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) : IsFiniteMeasure (complianceGuide S δ a b hd hg) :=
  doubleGuideMeasure_finite S.dynamics a b δ hd (S.dynamics_gap δ hg)

private theorem complianceGuide_gap (S : SpectralPort ι) (δ a b : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) : ∀ᵐ y ∂complianceGuide S δ a b hd hg, δ≤y :=
  doubleGuideMeasure_gap S.dynamics a b δ hd (S.dynamics_gap δ hg)

def physicalCompF (S : SpectralPort ι) (M δ a b : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (x : ℝ) : ℝ :=
  (M/(32*Real.pi^2))*inverseGuideMoment (complianceGuide S δ a b hd hg) 1 x

def shiftedCompGuide (S : SpectralPort ι) (δ x a b : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) : Measure ℝ :=
  (complianceGuide S δ a b hd hg).map (fun y=>x+y)

private theorem shiftedCompGuide_gap (S : SpectralPort ι) (δ x a b : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (hx : 0≤x) :
    ∀ᵐ y ∂shiftedCompGuide S δ x a b hd hg, δ≤y := by
  unfold shiftedCompGuide
  rw [ae_map_iff (by fun_prop : AEMeasurable (fun y : ℝ=>x+y) _) measurableSet_Ici]
  exact (complianceGuide_gap S δ a b hd hg).mono (fun y hy=>le_trans hy (le_add_of_nonneg_left hx))

theorem shifted_comp_guide_moment (S : SpectralPort ι) (δ x a b : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (t : ℝ) (n : ℕ) :
    inverseGuideMoment (shiftedCompGuide S δ x a b hd hg) n t =
      inverseGuideMoment (complianceGuide S δ a b hd hg) n (x+t) := by
  unfold inverseGuideMoment shiftedCompGuide
  rw [integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with y
  rw [show t+(x+y)=x+t+y by ring]

theorem physical_compliance_F_calibrated (S : SpectralPort ι) (M δ x a b : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) :
    physicalCompF S M δ a b hd hg x=M*guideWorkJ S.dynamics x a b/(4*Real.pi) := by
  unfold physicalCompF inverseGuideMoment
  simp only [pow_one]
  have H := measured_split_guide_transform S.dynamics x a b δ hd (S.dynamics_gap δ hg) hx ha hb
  change 8*Real.pi*guideWorkJ S.dynamics x a b =
    ∫ y, (x+y)⁻¹ ∂complianceGuide S δ a b hd hg at H
  rw [← H]
  field_simp [Real.pi_ne_zero]
  ring

theorem literal_comp_tail_uses_guide (S : SpectralPort ι) (δ x a b t : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (ht : 0≤t) :
    compTail S x a b t=inverseGuideMoment (shiftedCompGuide S δ x a b hd hg) 1 t := by
  rw [shifted_comp_guide_moment]
  have H := measured_split_guide_transform S.dynamics (x+t) a b δ hd (S.dynamics_gap δ hg)
    (add_nonneg hx ht) ha hb
  unfold inverseGuideMoment
  simp only [pow_one]
  rw [show (∫ y, (x+t+y)⁻¹ ∂complianceGuide S δ a b hd hg)=
      8*Real.pi*guideWorkJ S.dynamics (x+t) a b from H.symm]
  unfold guideWorkJ compTail
  exact (mul_div_cancel₀ _ (by positivity : 8*Real.pi≠0)).symm

def complianceResponse (S : SpectralPort ι) (M δ x a b : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (z : ℝ) :=
  (M/(32*Real.pi^2))*averagedResponse (shiftedCompGuide S δ x a b hd hg) z

theorem complianceResponse_is_original (S : SpectralPort ι) (M δ x a b z : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hz : 0≤z) :
    z*complianceResponse S M δ x a b hd hg z=compKernelOriginal S M x a b z := by
  unfold complianceResponse compKernelOriginal
  rw [← mul_assoc,mul_comm z (M/(32*Real.pi^2))]
  congr 1
  unfold averagedResponse
  apply integral_congr_ae
  filter_upwards [parameter_ae] with u hu
  have hV : 0≤parameterFraction u*z :=
    mul_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)) hz
  have H := (literal_comp_tail_uses_guide S δ x a b _ hd hg hx ha hb hV).symm
  unfold inverseGuideMoment at H
  simpa only [pow_one,add_comm] using H

theorem physical_comp_first (S : SpectralPort ι) (M δ x a b : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hx : -δ<x) :
    HasDerivAt (physicalCompF S M δ a b hd hg)
      (-(M/(32*Real.pi^2))*inverseGuideMoment (complianceGuide S δ a b hd hg) 2 x) x := by
  let _ := complianceGuide_finite S δ a b hd hg
  have H := (inverseGuideMoment_derivative (complianceGuide S δ a b hd hg) 1 δ x
    (complianceGuide_gap S δ a b hd hg) hx).const_mul (M/(32*Real.pi^2))
  have E : -(M/(32*Real.pi^2))*inverseGuideMoment (complianceGuide S δ a b hd hg) 2 x =
      (M/(32*Real.pi^2))*(-(1:ℝ)*inverseGuideMoment (complianceGuide S δ a b hd hg) 2 x) := by ring
  rw [E]
  unfold physicalCompF
  simpa only [Nat.cast_one,show (1:ℕ)+1=2 by rfl] using H

theorem physical_comp_second (S : SpectralPort ι) (M δ x a b : ℝ)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hx : -δ<x) :
    HasDerivAt (deriv (physicalCompF S M δ a b hd hg))
      (2*(M/(32*Real.pi^2))*inverseGuideMoment (complianceGuide S δ a b hd hg) 3 x) x := by
  let _ := complianceGuide_finite S δ a b hd hg
  have H := (inverseGuideMoment_derivative (complianceGuide S δ a b hd hg) 2 δ x
    (complianceGuide_gap S δ a b hd hg) hx).const_mul (-(M/(32*Real.pi^2)))
  have H' : HasDerivAt (fun t=>-(M/(32*Real.pi^2))*inverseGuideMoment
      (complianceGuide S δ a b hd hg) 2 t)
        (-(M/(32*Real.pi^2))*(-(2:ℝ)*inverseGuideMoment (complianceGuide S δ a b hd hg) 3 x)) x := by
    exact H
  have hU : ∀ᶠ t : ℝ in 𝓝 x, t∈Ioi (-δ) := Ioi_mem_nhds hx
  have E : 2*(M/(32*Real.pi^2))*inverseGuideMoment (complianceGuide S δ a b hd hg) 3 x =
      -(M/(32*Real.pi^2))*(-(2:ℝ)*inverseGuideMoment (complianceGuide S δ a b hd hg) 3 x) := by ring
  rw [E]
  exact H'.congr_of_eventuallyEq (hU.mono (fun t ht=>(physical_comp_first S M δ t a b hd hg ht).deriv))

theorem original_compliance_first_two_response_derivatives (S : SpectralPort ι)
    (M δ x a b : ℝ) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hx : 0≤x) :
    let F := physicalCompF S M δ a b hd hg
    let R := complianceResponse S M δ x a b hd hg
    HasDerivAt R (deriv F x/6) 0 ∧ HasDerivAt (deriv R) (deriv (deriv F) x/30) 0 := by
  intro F R
  let C := M/(32*Real.pi^2)
  let μ := shiftedCompGuide S δ x a b hd hg
  have hmap : Measurable (fun y : ℝ=>x+y) := by fun_prop
  let _ := complianceGuide_finite S δ a b hd hg
  let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hG := shiftedCompGuide_gap S δ x a b hd hg hx
  have h₁ := (averaged_first μ δ hd hG).const_mul C
  have h₂ := (averaged_second μ δ hd hG).const_mul C
  have H₁ : deriv F x=_ := (physical_comp_first S M δ x a b hd hg (by linarith)).deriv
  have H₂ : deriv (deriv F) x=_ := (physical_comp_second S M δ x a b hd hg (by linarith)).deriv
  constructor
  · rw [H₁]
    have H := shifted_comp_guide_moment S δ x a b hd hg 0 2
    change inverseGuideMoment μ 2 0=_ at H
    rw [H,add_zero] at h₁
    change HasDerivAt (fun t=>C*averagedResponse μ t)
      (-(M/(32*Real.pi^2))*inverseGuideMoment (complianceGuide S δ a b hd hg) 2 x/6) 0
    convert h₁ using 1
    dsimp only [C]
    ring
  · rw [H₂]
    have H := shifted_comp_guide_moment S δ x a b hd hg 0 3
    change inverseGuideMoment μ 3 0=_ at H
    rw [H,add_zero] at h₂
    have hU : ∀ᶠ z : ℝ in 𝓝 (0:ℝ), z∈Ioi (-δ/2) :=
      Ioi_mem_nhds (div_neg_of_neg_of_pos (neg_neg_of_pos hd) (by norm_num : (0:ℝ)<2))
    have h₂' := h₂.congr_of_eventuallyEq (hU.mono
      (fun z hz=>by
        have D := jetMoment_derivative μ δ z 1 0 hd hG hz
        have hU' : ∀ᶠ t : ℝ in 𝓝 z, t∈Ioi (-δ/2) := Ioi_mem_nhds (mem_Ioi.1 hz)
        have A := D.congr_of_eventuallyEq (hU'.mono
          (fun t ht=>averaged_eq_jet μ δ t hd hG ht))
        have E := (A.const_mul C).deriv
        have HF := A.deriv
        change deriv R z=C*deriv (averagedResponse μ) z
        rw [HF]
        exact E))
    convert h₂' using 1
    dsimp only [C]
    ring

#print axioms physical_compliance_F_calibrated
#print axioms complianceResponse_is_original
#print axioms original_compliance_first_two_response_derivatives
end
end SAQG.Full.Dynamics.Section16ComplianceSlope
