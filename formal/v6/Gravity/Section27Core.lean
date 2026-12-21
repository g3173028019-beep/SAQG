import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! RECOVERY DRAFT: this combines retained original definitions/proofs with
newly reconstructed pieces of the radial core source. No original byte
identity or post-reset compiler success is asserted. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen

def coreArea (w : ℝ→ℝ) (ρ : ℝ) : ℝ := ∫ v in (0:ℝ)..ρ, w v

def coreMoment (w : ℝ→ℝ) (ρ : ℝ) : ℝ := ∫ v in (0:ℝ)..ρ, v*w v

def coreRadius (w : ℝ→ℝ) (c ρ : ℝ) : ℝ :=
  ρ-c*(∫ v in (0:ℝ)..ρ,(ρ-v)*w v)

theorem core_radius_expanded {w : ℝ→ℝ} (hw : Continuous w) (c ρ : ℝ) :
    coreRadius w c ρ=ρ-c*(ρ*coreArea w ρ-coreMoment w ρ) := by
  unfold coreRadius coreArea coreMoment
  have h₀ : Continuous (fun v => ρ*w v) := continuous_const.mul hw
  have h₁ : Continuous (fun v => v*w v) := continuous_id.mul hw
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (h₀.intervalIntegrable _ _) (h₁.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

private theorem fromZero_deriv {w : ℝ→ℝ} (hw : Continuous w) (ρ : ℝ) :
    HasDerivAt (coreArea w) (w ρ) ρ :=
  intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
    hw.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt

theorem core_radius_first {w : ℝ→ℝ} (hw : Continuous w) (c ρ : ℝ) :
    HasDerivAt (coreRadius w c) (1-c*coreArea w ρ) ρ := by
  rw [show coreRadius w c = (fun r : ℝ=>r-c*(r*coreArea w r-coreMoment w r)) from
    funext (core_radius_expanded hw c)]
  have hA := fromZero_deriv hw ρ
  have hB := fromZero_deriv (continuous_id.mul hw) ρ
  have hρ : HasDerivAt (fun x : ℝ=>x) 1 ρ := hasDerivAt_id ρ
  have hD := hρ.sub (((hρ.mul hA).sub hB).const_mul c)
  change HasDerivAt (fun r : ℝ=>r-c*(r*coreArea w r-coreMoment w r))
    (1-c*(1*coreArea w ρ+ρ*w ρ-ρ*w ρ)) ρ at hD
  simpa only [one_mul,add_sub_cancel_right] using hD

theorem core_radius_second {w : ℝ→ℝ} (hw : Continuous w) (c ρ : ℝ) :
    HasDerivAt (deriv (coreRadius w c)) (-c*w ρ) ρ := by
  have h (r : ℝ) : deriv (coreRadius w c) r=1-c*coreArea w r :=
    (core_radius_first hw c r).deriv
  rw [show deriv (coreRadius w c)=(fun r=>1-c*coreArea w r) from funext h]
  have h₀ : HasDerivAt (fun _ : ℝ=>(1:ℝ)) 0 ρ := hasDerivAt_const ρ 1
  have hD := h₀.sub ((fromZero_deriv hw ρ).const_mul c)
  change HasDerivAt ((fun _ : ℝ=>(1:ℝ))-(fun y=>c*coreArea w y)) (-c*w ρ) ρ
  rw [show -c*w ρ=(0:ℝ)-c*w ρ by ring]
  exact hD

structure Profile where
  w : ℝ→ℝ
  smooth : Continuous w
  nonneg : ∀ v, 0≤w v
  a : ℝ
  b : ℝ
  apos : 0<a
  hab : a≤b
  quiet_before : ∀ v, v≤a → w v=0
  quiet_after : ∀ v, b≤v → w v=0
  unit : coreArea w b=1

theorem core_exact_centre (W : Profile) (c ρ : ℝ) (hρ : 0≤ρ) (ha : ρ≤W.a) :
    coreRadius W.w c ρ=ρ := by
  unfold coreRadius
  have e : (∫ v in (0:ℝ)..ρ,(ρ-v)*W.w v)=0 := by
    calc
      _ = ∫ v in (0:ℝ)..ρ,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le hρ] at hv
        change (ρ-v)*W.w v=0
        rw [W.quiet_before v (hv.2.trans ha),mul_zero]
      _ = _ := by simp
  rw [e,mul_zero,sub_zero]

theorem core_area_exterior (W : Profile) {ρ : ℝ} (hρ : W.b≤ρ) :
    coreArea W.w ρ=1 := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (W.smooth.intervalIntegrable (μ:=volume) 0 W.b)
    (W.smooth.intervalIntegrable (μ:=volume) W.b ρ)
  have hz : (∫ v in W.b..ρ,W.w v)=0 := by
    calc
      _ = ∫ v in W.b..ρ,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le hρ] at hv
        exact W.quiet_after v hv.1
      _ = 0 := intervalIntegral.integral_zero
  change coreArea W.w W.b+(∫ v in W.b..ρ,W.w v)=coreArea W.w ρ at h
  rw [W.unit,hz,add_zero] at h
  exact h.symm

theorem core_moment_exterior (W : Profile) {ρ : ℝ} (hρ : W.b≤ρ) :
    coreMoment W.w ρ=coreMoment W.w W.b := by
  have hC := continuous_id.mul W.smooth
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ:=volume) 0 W.b)
    (hC.intervalIntegrable (μ:=volume) W.b ρ)
  have hz : (∫ v in W.b..ρ,v*W.w v)=0 := by
    calc
      _ = ∫ v in W.b..ρ,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le hρ] at hv
        change v*W.w v=0
        rw [W.quiet_after v hv.1,mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  change coreMoment W.w W.b+(∫ v in W.b..ρ,v*W.w v)=coreMoment W.w ρ at h
  rw [hz,add_zero] at h
  exact h.symm

theorem core_missing_angle_and_equal_radius (W : Profile) (c ρ : ℝ)
    (hc : c<1) (hr : W.b≤ρ) :
    let σ := ρ+c*coreMoment W.w W.b/(1-c)
    deriv (coreRadius W.w c) ρ=1-c ∧
      coreRadius W.w c ρ=(1-c)*σ ∧
      2*Real.pi*coreRadius W.w c ρ=2*Real.pi*((1-c)*σ) := by
  intro σ
  have h₁ : deriv (coreRadius W.w c) ρ=1-c := by
    rw [(core_radius_first W.smooth c ρ).deriv,core_area_exterior W hr,mul_one]
  have h₂ : coreRadius W.w c ρ=(1-c)*σ := by
    rw [core_radius_expanded W.smooth,core_area_exterior W hr,core_moment_exterior W hr]
    dsimp [σ]
    field_simp [sub_ne_zero.mpr hc.ne']
    <;> ring
  exact ⟨h₁,h₂,congrArg (fun z=>2*Real.pi*z) h₂⟩

theorem core_radius_lower (W : Profile) (c ρ : ℝ) (hc : 0≤c) (hρ : 0≤ρ) :
    (1-c)*ρ≤coreRadius W.w c ρ := by
  have q : coreArea W.w ρ≤1 := by
    rcases le_or_gt W.b ρ with hr|hr
    · exact (core_area_exterior W hr).le
    · have hI := intervalIntegral.integral_add_adjacent_intervals
        (W.smooth.intervalIntegrable (μ:=volume) 0 ρ) (W.smooth.intervalIntegrable (μ:=volume) ρ W.b)
      have hz : 0≤∫ v in ρ..W.b,W.w v :=
        intervalIntegral.integral_nonneg hr.le (fun v _ => W.nonneg v)
      change coreArea W.w ρ+(∫ v in ρ..W.b,W.w v)=coreArea W.w W.b at hI
      rw [W.unit] at hI
      linarith
  have hm : 0≤coreMoment W.w ρ := by
    unfold coreMoment
    apply intervalIntegral.integral_nonneg hρ
    exact fun v hv => mul_nonneg hv.1 (W.nonneg v)
  have hA : ρ*coreArea W.w ρ ≤ ρ*1 := mul_le_mul_of_nonneg_left q hρ
  have hM : c*(ρ*coreArea W.w ρ-coreMoment W.w ρ)≤c*ρ :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  rw [core_radius_expanded W.smooth]
  linarith

theorem core_positive_radius (W : Profile) (c ρ : ℝ)
    (hc : 0≤c) (hsub : c<1) (hρ : 0<ρ) :
    0<coreRadius W.w c ρ :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr hsub) hρ) (core_radius_lower W c ρ hc hρ.le)

theorem core_curvature_times_radius (W : Profile) (c ρ : ℝ) :
    -deriv (deriv (coreRadius W.w c)) ρ=c*W.w ρ := by
  rw [(core_radius_second W.smooth c ρ).deriv]
  ring

#print axioms core_radius_expanded
#print axioms core_radius_first
#print axioms core_radius_second
#print axioms core_exact_centre
#print axioms core_area_exterior
#print axioms core_moment_exterior
#print axioms core_missing_angle_and_equal_radius
#print axioms core_positive_radius
#print axioms core_curvature_times_radius
end SAQG.Full.Gravity.ProductScreen
