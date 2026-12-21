import Dynamics.Section16PoleCalibration
import Dynamics.Section16IntegratedOrder
import Dynamics.Section16SpacelikeTaylor
import Dynamics.Section16RigidSlope

/-! Original pole:slopes: derivatives of the literal collective
response match the rigid one at first order, with the extra f′(0)
on the second. The common static normalization is not changed. -/
namespace SAQG.Full.Dynamics.Section16PoleSlope
open Set Filter MeasureTheory SAQG.Quantum
open Section16PoleCalibration Section16IntegratedOrder Section16StaticTrace Section16StaticIntegral
open Section16Reciprocal Section16RigidSlope Section16SpacelikeTaylor
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem collective_inverse_second_moment (S : SpectralPort ι) (x a b δ t : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ) (ht : 0≤t)
    (hg : ∀ i, δ≤S.mass i^2) :
    inverseGuideMoment (axialGapMeasure S x a b) 2 t=g a b (x+inversePort S t) := by
  let μ := axialGapMeasure S x a b
  have hμ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hgap : ∀ᵐ y ∂μ, δ≤y := axialGapMeasure_gap S x a b δ hg
  have H (r : ℝ) (hr : 0≤r) :
      inverseGuideMoment μ 1 r=entropyRectangle S x a b hx ha.le hb.le 1 r := by
    have h := original_collective_reciprocal_is_static_tail S x a b δ r hx ha.le hb.le hd hr hg
    have E := literal_pole_tail_equals_common_shift S x a b δ r 1 hx ha.le hb.le hd hr hg
    change (∫ l, staticDensity S.dynamics x a b (l+r) ∂ringTime)=_ at E
    simpa only [inverseGuideMoment,pow_one,add_comm,μ] using h.trans E
  have D := (inverseGuideMoment_derivative μ 1 δ t hgap (by linarith)).hasDerivWithinAt
    (s:=Ici (0:ℝ))
  have E := (entropy_rectangle_derivative S x a b hx ha.le hb.le 1 t ht).hasDerivWithinAt
    (s:=Ici (0:ℝ))
  have E' := E.congr (fun r hr=>H r hr) (H t ht)
  have hu := (uniqueDiffWithinAt_Ici t).mono (Ici_subset_Ici.2 ht)
  have hEq := D.derivWithin hu |>.symm.trans (E'.derivWithin hu)
  simp only [Nat.cast_one,neg_one_mul,neg_inj] at hEq
  rw [hEq,staticDensity_eq_literal_g S x a b t hx ha.le hb.le ht]

theorem collective_inverse_third_moment (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    2*inverseGuideMoment (axialGapMeasure S x a b) 3 0 =
      -(moment S 2 0/(moment S 1 0)^2)*gSlope a b (x+inversePort S 0) := by
  let μ := axialGapMeasure S x a b
  have hμ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hgap : ∀ᵐ y ∂μ, δ≤y := axialGapMeasure_gap S x a b δ hg
  have H (r : ℝ) (hr : 0≤r) : inverseGuideMoment μ 2 r=g a b (x+inversePort S r) :=
    collective_inverse_second_moment S x a b δ r hx ha hb hd hr hg
  have hW : 0<x+inversePort S 0 :=
    add_pos_of_nonneg_of_pos hx (inv_pos.2 (moment_one_pos S 0 le_rfl))
  have D := (inverseGuideMoment_derivative μ 2 δ 0 hgap (by linarith)).hasDerivWithinAt
    (s:=Ici (0:ℝ))
  have E := ((literal_gap_log_derivative a b _ ha hb hW).comp 0
    ((inverse_port_derivative S 0 le_rfl).const_add x)).hasDerivWithinAt
      (s:=Ici (0:ℝ))
  have E' := E.congr (fun r hr=>H r hr) (H 0 le_rfl)
  have hu := uniqueDiffWithinAt_Ici (0:ℝ)
  have hEq := D.derivWithin hu |>.symm.trans (E'.derivWithin hu)
  norm_num at hEq
  linarith only [hEq,show -(moment S 2 0/(moment S 1 0)^2)*gSlope a b (x+inversePort S 0) =
      -(gSlope a b (x+inversePort S 0)*(moment S 2 0/(moment S 1 0)^2)) by ring]

def collectiveResponse (S : SpectralPort ι) (M x a b z : ℝ) :=
  (M/(32*Real.pi^2))*averagedResponse (axialGapMeasure S x a b) z

theorem collectiveResponse_is_original (S : SpectralPort ι) (M x a b δ z : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0<δ) (hz : 0≤z) (hg : ∀ i, δ≤S.mass i^2) :
    z*collectiveResponse S M x a b z=poleKernelOriginal S M x a b z := by
  unfold collectiveResponse poleKernelOriginal
  rw [← mul_assoc,mul_comm z (M/(32*Real.pi^2))]
  congr 1
  unfold averagedResponse poleTail
  apply integral_congr_ae
  filter_upwards [parameter_ae] with u hu
  have hV : 0≤parameterFraction u*z :=
    mul_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)) hz
  exact original_collective_reciprocal_is_static_tail S x a b δ _ hx ha hb hd hV hg

theorem original_collective_first_two_response_derivatives (S : SpectralPort ι)
    (M x a b δ : ℝ) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) :
    let C := M/(32*Real.pi^2)
    let y₀ := inversePort S 0
    let f₁ := moment S 2 0/(moment S 1 0)^2
    HasDerivAt (collectiveResponse S M x a b) (deriv (rigidReference a b C y₀) x/6) 0 ∧
      HasDerivAt (deriv (collectiveResponse S M x a b))
        (f₁*deriv (deriv (rigidReference a b C y₀)) x/30) 0 := by
  intro C y₀ f₁
  let μ := axialGapMeasure S x a b
  have hμ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hgap : ∀ᵐ y ∂μ, δ≤y := axialGapMeasure_gap S x a b δ hg
  have hW : 0<x+y₀ := add_pos_of_nonneg_of_pos hx (inv_pos.2 (moment_one_pos S 0 le_rfl))
  have h₁ := (averaged_first μ δ hd hgap).const_mul C
  have h₂ := (averaged_second μ δ hd hgap).const_mul C
  have hR₁ := (rigidReference_first a b C y₀ x ha hb hW).deriv
  have hR₂ := (rigidReference_second a b C y₀ x ha hb hW).deriv
  constructor
  · rw [hR₁]
    rw [show inverseGuideMoment μ 2 0=g a b (x+y₀) from
      collective_inverse_second_moment S x a b δ 0 hx ha hb hd le_rfl hg] at h₁
    change HasDerivAt (fun t=>C*averagedResponse μ t) ((-C*g a b (x+y₀))/6) 0
    convert h₁ using 1
    ring
  · rw [hR₂]
    have hMom : 2*inverseGuideMoment μ 3 0=-f₁*gSlope a b (x+y₀) :=
      collective_inverse_third_moment S x a b δ hx ha hb hd hg
    have hU : ∀ᶠ z : ℝ in 𝓝 (0:ℝ), z∈Ioi (-δ/2) :=
      Ioi_mem_nhds (div_neg_of_neg_of_pos (neg_neg_of_pos hd) (by norm_num : (0:ℝ)<2))
    have h₂' := h₂.congr_of_eventuallyEq (hU.mono
      (fun z hz=>by
        have D := jetMoment_derivative μ δ z 1 0 hd hgap hz
        have hU' : ∀ᶠ t : ℝ in 𝓝 z, t∈Ioi (-δ/2) := Ioi_mem_nhds (mem_Ioi.1 hz)
        have A := D.congr_of_eventuallyEq (hU'.mono
          (fun t ht=>averaged_eq_jet μ δ t hd hgap ht))
        have E := (A.const_mul C).deriv
        have F := A.deriv
        change deriv (collectiveResponse S M x a b) z=C*deriv (averagedResponse μ) z
        rw [F]
        exact E))
    convert h₂' using 1
    rw [show f₁*(-C*gSlope a b (x+y₀))/30 =
      C*((-f₁*gSlope a b (x+y₀))/30) by ring,← hMom]
    ring

#print axioms collective_inverse_second_moment
#print axioms collective_inverse_third_moment
#print axioms collectiveResponse_is_original
#print axioms original_collective_first_two_response_derivatives
end
end SAQG.Full.Dynamics.Section16PoleSlope
