import Gravity.Section27ProductScreen
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Exact nontrivial, positive, spatially uniform compact-in-time pulse
on any supplied quiet screen, with H=0. Time u<2 is the physical
solution. For u≥2 the guard merely gives a global positive chart
extension as required by Fields; it is not a claimed vacuum evolution.
This example does not assert a solution for arbitrary contrast P. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology Filter
namespace SAQG.Full.Gravity.ProductScreen

def pulseVelocity (u : ℝ) : ℝ :=
  Real.smoothTransition u*(1-Real.smoothTransition (u-2))

theorem pulseVelocity_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) pulseVelocity := by
  exact Real.smoothTransition.contDiff.mul
    (ContDiff.sub contDiff_const (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

theorem pulseVelocity_bound (u : ℝ) : 0≤pulseVelocity u ∧ pulseVelocity u≤1 := by
  have h := Real.smoothTransition.nonneg u
  have h₁ := Real.smoothTransition.le_one u
  have h₂ := sub_nonneg.mpr (Real.smoothTransition.le_one (u-2))
  have h₃ : 1-Real.smoothTransition (u-2)≤1 := by
    linarith only [Real.smoothTransition.nonneg (u-2)]
  unfold pulseVelocity
  exact ⟨mul_nonneg h h₂, by simpa only [one_mul] using mul_le_mul h₁ h₃ h₂ (by norm_num)⟩

theorem pulseVelocity_before {u : ℝ} (hu : u≤0) : pulseVelocity u=0 := by
  simp [pulseVelocity,Real.smoothTransition.zero_of_nonpos hu]

theorem pulseVelocity_after {u : ℝ} (hu : 3≤u) : pulseVelocity u=0 := by
  have h : 1≤u-2 := by linarith
  simp [pulseVelocity,Real.smoothTransition.one_of_one_le h]

theorem pulseVelocity_on_physical_interval {u : ℝ} (hu : u≤2) :
    pulseVelocity u=Real.smoothTransition u := by
  simp [pulseVelocity,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu)]

private theorem pulseVelocity_primitive_bound (u : ℝ) : coreArea pulseVelocity u≤3 := by
  have hC := pulseVelocity_smooth.continuous
  have hB (t : ℝ) (ht : 0≤t) (ht' : t≤3) : coreArea pulseVelocity t≤3 := by
    unfold coreArea
    have h := intervalIntegral.integral_mono_on (μ:=volume) ht (hC.intervalIntegrable 0 t)
      (continuous_const.intervalIntegrable 0 t)
      (fun v _ => (pulseVelocity_bound v).2)
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at h
    exact h.trans ht' 
  by_cases hu : u<0
  · have hzero : (∫ v in u..(0:ℝ),pulseVelocity v) = 0 := by
      calc
        _ = ∫ v in u..(0:ℝ), (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro v hv
          rw [uIcc_of_le hu.le] at hv
          exact pulseVelocity_before hv.2
        _ = 0 := intervalIntegral.integral_zero
    rw [coreArea,intervalIntegral.integral_symm (a:=u) (b:=0),hzero,neg_zero]
    norm_num
  · have hu₀ : 0≤u := le_of_not_gt hu
    by_cases hu₃ : u≤3
    · exact hB u hu₀ hu₃
    · have hu₃' : 3≤u := (lt_of_not_ge hu₃).le
      have hzero : (∫ v in (3:ℝ)..u,pulseVelocity v)=0 := by
        calc
          _ = ∫ v in (3:ℝ)..u, (0:ℝ) := by
            apply intervalIntegral.integral_congr
            intro v hv
            rw [uIcc_of_le hu₃'] at hv
            exact pulseVelocity_after hv.1
          _ = 0 := intervalIntegral.integral_zero
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hC.intervalIntegrable (μ:=volume) 0 3) (hC.intervalIntegrable (μ:=volume) 3 u)
      change coreArea pulseVelocity 3+(∫ v in (3:ℝ)..u,pulseVelocity v)=coreArea pulseVelocity u at hsplit
      rw [hzero,add_zero] at hsplit
      rw [←hsplit]
      exact hB 3 (by norm_num) le_rfl

def explicitPulseA (u : ℝ) : ℝ := 1-coreArea pulseVelocity u/6

theorem explicitPulseA_positive (u : ℝ) : 0<explicitPulseA u := by
  unfold explicitPulseA
  linarith only [pulseVelocity_primitive_bound u]

private theorem explicitPulseA_first (u : ℝ) :
    HasDerivAt explicitPulseA (-pulseVelocity u/6) u := by
  have hC := pulseVelocity_smooth.continuous
  have h : HasDerivAt (coreArea pulseVelocity) (pulseVelocity u) u :=
    intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable _ _)
      hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
  change HasDerivAt (fun i : ℝ => (1:ℝ)-coreArea pulseVelocity i/6) _ u
  rw [neg_div]
  exact (h.div_const 6).const_sub 1

theorem explicitPulseA_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) explicitPulseA := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun u=>(explicitPulseA_first u).differentiableAt,?_⟩
  rw [show deriv explicitPulseA=(fun u=>-pulseVelocity u/6) from funext fun u=>(explicitPulseA_first u).deriv]
  exact pulseVelocity_smooth.neg.div_const 6

theorem actual_explicit_pulse_initial_and_late_slope :
    explicitPulseA 0=1 ∧ deriv explicitPulseA 0=0 ∧
    ∀ u, 1≤u → u<2 → deriv explicitPulseA u=-(1/6:ℝ) := by
  refine ⟨by simp [explicitPulseA,coreArea], ?_,?_⟩
  · rw [(explicitPulseA_first 0).deriv,pulseVelocity_before le_rfl]
    norm_num
  · intro u hu₀ hu₁
    rw [(explicitPulseA_first u).deriv,pulseVelocity_on_physical_interval hu₁.le,
      Real.smoothTransition.one_of_one_le hu₀]
    ring

theorem explicitPulseA_physical_accel (u : ℝ) (hu : u<2) :
    deriv (deriv explicitPulseA) u=-deriv Real.smoothTransition u/6 := by
  rw [show deriv explicitPulseA=(fun t=>-pulseVelocity t/6) from funext fun t=>(explicitPulseA_first t).deriv]
  have hev : pulseVelocity =ᶠ[𝓝 u] Real.smoothTransition := by
    filter_upwards [Iio_mem_nhds hu] with t ht
    exact pulseVelocity_on_physical_interval (show t<2 from ht).le
  have hv := (pulseVelocity_smooth.differentiable (by simp) u).hasDerivAt
  have hd : HasDerivAt (fun t=>-pulseVelocity t/6) (-deriv pulseVelocity u/6) u := by
    simpa only [Pi.neg_apply] using hv.neg.div_const 6
  rw [hd.deriv,hev.deriv_eq]

def uniformPulseReadout (F : ℝ) (p : Point) : ℝ :=
  (4*F/6)*explicitPulseA p.u*deriv Real.smoothTransition p.u

theorem actual_uniform_pulse_readout_smooth (F : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun u : ℝ=>(4*F/6)*explicitPulseA u*deriv Real.smoothTransition u) :=
  (contDiff_const.mul explicitPulseA_smooth).mul
    (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2

theorem actual_uniform_pulse_is_positive_and_nonzero (F : ℝ) (hF : 0<F) :
    (∀ p, 0≤uniformPulseReadout F p) ∧
      ∃ u∈Ioo (0:ℝ) 1, 0<uniformPulseReadout F ⟨u,0,0,0⟩ := by
  have hF' : 0<4*F/6 := by positivity
  constructor
  · intro p
    exact mul_nonneg (mul_pos hF' (explicitPulseA_positive p.u)).le
      (Real.smoothTransition.monotone.deriv_nonneg (x:=p.u))
  · obtain ⟨u,hu,hdu⟩ := exists_deriv_eq_slope Real.smoothTransition
      (by norm_num : (0:ℝ)<1) Real.smoothTransition.continuous.continuousOn
      ((Real.smoothTransition.contDiff (n:=1)).differentiable (by simp)).differentiableOn
    refine ⟨u,hu,?_⟩
    unfold uniformPulseReadout
    change 0<(4*F/6)*explicitPulseA u*deriv Real.smoothTransition u
    rw [hdu,Real.smoothTransition.one,Real.smoothTransition.zero,sub_zero,div_one,mul_one]
    exact mul_pos hF' (explicitPulseA_positive u)

theorem actual_uniform_pulse_off_support (F : ℝ) (p : Point) (h : p.u<0 ∨ 1<p.u) :
    uniformPulseReadout F p=0 := by
  have he : deriv Real.smoothTransition p.u=0 := by
    rcases h with h | h
    · have hh : Real.smoothTransition =ᶠ[𝓝 p.u] (fun _ : ℝ=>(0:ℝ)) := by
        filter_upwards [Iio_mem_nhds h] with t ht
        exact Real.smoothTransition.zero_of_nonpos (show t<0 from ht).le
      rw [hh.deriv_eq,deriv_const]
    · have hh : Real.smoothTransition =ᶠ[𝓝 p.u] (fun _ : ℝ=>(1:ℝ)) := by
        filter_upwards [Ioi_mem_nhds h] with t ht
        exact Real.smoothTransition.one_of_one_le (show 1<t from ht).le
      rw [hh.deriv_eq,deriv_const]
  rw [uniformPulseReadout,he,mul_zero]

def uniformPulseFields (D : Fields) : Fields where
  A := explicitPulseA
  A_pos := explicitPulseA_positive
  A_smooth := explicitPulseA_smooth.of_le (by simp)
  H := fun _ _=>0
  H_smooth := by intros; exact contDiff_const
  h := D.h
  hi := D.hi
  h_sym := D.h_sym
  hi_sym := D.hi_sym
  inv_right := D.inv_right
  h_smooth := D.h_smooth
  hi_smooth := D.hi_smooth

theorem actual_uniform_pulse_solves_all_original_components (D : Fields) (F : ℝ) (p : Point)
    (hu : p.u<2)
    (hdet : 0<detScreen D p)
    (hJoint : ∀ i j, ContDiff ℝ 2 (fun x=>D.h x i j))
    (hiJoint : ∀ i j, ContDiff ℝ 1 (fun x=>D.hi x i j))
    (ρ : Point→ℝ) (quiet : ρ p=2*F*quietGaussian (uniformPulseFields D) p) :
    ∀ i j, fieldEquation (uniformPulseFields D) F ρ (uniformPulseReadout F) p i j := by
  let U := uniformPulseFields D
  apply (actual_smooth_quiet_screen_full_local_pulse U F ρ (uniformPulseReadout F) p
    quiet hdet hJoint hiJoint).2
  have hg (q : Point) (i : SIndices) : gradH U q i=0 := by
    simp [gradH,dH,coordDeriv,height,U,uniformPulseFields,s2,deriv_const]
  have hl : screenLaplacian U p=0 := by
    simp [screenLaplacian,coordDeriv,s2,hg,deriv_const]
  rw [hl,mul_zero,sub_zero]
  change -4*F*explicitPulseA p.u*deriv (deriv explicitPulseA) p.u=_
  rw [explicitPulseA_physical_accel p.u hu,uniformPulseReadout]
  ring

#print axioms pulseVelocity_smooth
#print axioms explicitPulseA_positive
#print axioms explicitPulseA_smooth
#print axioms actual_explicit_pulse_initial_and_late_slope
#print axioms actual_uniform_pulse_readout_smooth
#print axioms actual_uniform_pulse_is_positive_and_nonzero
#print axioms actual_uniform_pulse_off_support
#print axioms actual_uniform_pulse_solves_all_original_components
end SAQG.Full.Gravity.ProductScreen
