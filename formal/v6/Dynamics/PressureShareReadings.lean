import Dynamics.PressureShareMeasuredLine
import Dynamics.PressureDivider
import Dynamics.MixedPairResidue
import Dynamics.GuideAbsoluteTest

/-! Actual homogeneous-time parallel and transverse readouts at the
proposed fixed measured divider. Both use the same physical mixed pair
measure and the actual positive held pressure cut. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open MeasureTheory Set Filter PressureLineMoments PressureGapExpansion SAQG.Quantum
open scoped Topology
set_option maxHeartbeats 1450000

def heldPressureKernel (P : PositiveShearMeasure) (C z : ℝ) :=
  C*(z*P.response z)

theorem held_pressure_kernel_formula (P : PositiveShearMeasure) (C z : ℝ)
    (hz : -P.minGap<z) :
    heldPressureKernel P C z =
      C*(z*P.mu.real univ-z^2*inverseGuideMoment P.mu 1 z) := by
  letI := P.finite
  have hδ : 0<P.minGap+z := by linarith
  have hI : Integrable (fun s : ℝ => (z+s)⁻¹) P.mu := by
    apply (integrable_const ((P.minGap+z)⁻¹)).mono'
      (show Measurable (fun s : ℝ => (z+s)⁻¹) by fun_prop).aestronglyMeasurable
    filter_upwards [P.gap] with s hs
    have hp : 0<z+s := by linarith
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le)]
    exact inv_anti₀ hδ (by linarith)
  have H : P.response z=P.mu.real univ-z*inverseGuideMoment P.mu 1 z := by
    unfold PositiveShearMeasure.response inverseGuideMoment
    simp only [pow_one]
    rw [← integral_const_mul,← show (∫ _ : ℝ,(1:ℝ) ∂P.mu)=P.mu.real univ by simp,
      ← integral_sub (integrable_const _) (hI.const_mul z)]
    apply integral_congr_ae
    filter_upwards [P.gap] with s hs
    have hh : s+z≠0 := (show 0<s+z by linarith).ne'
    rw [add_comm z s]
    field_simp [hh]
    <;> ring
  rw [heldPressureKernel,H]
  ring

theorem held_pressure_kernel_derivative (P : PositiveShearMeasure) (C z : ℝ)
    (hz : -P.minGap<z) :
    HasDerivAt (heldPressureKernel P C)
      (C*(P.mu.real univ-2*z*inverseGuideMoment P.mu 1 z+
          z^2*inverseGuideMoment P.mu 2 z)) z := by
  letI := P.finite
  have H := inverseGuideMoment_derivative P.mu 1 P.minGap z P.gap hz
  have A := ((hasDerivAt_id z).mul_const (P.mu.real univ))
  have B := ((hasDerivAt_id z).pow 2).mul H
  have E := (A.sub B).const_mul C
  have hU : ∀ᶠ t : ℝ in 𝓝 z,-P.minGap<t := Ioi_mem_nhds hz
  have he : ∀ᶠ t : ℝ in 𝓝 z, heldPressureKernel P C t=
      C*(t*P.mu.real univ-t^2*inverseGuideMoment P.mu 1 t) :=
    hU.mono fun t ht => held_pressure_kernel_formula P C t ht
  have T := E.congr_of_eventuallyEq he
  convert T using 1
  simp only [id_eq,Nat.cast_ofNat,Nat.cast_one,one_mul,pow_one,neg_mul,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
  ring

theorem held_pressure_kernel_two_derivatives (P : PositiveShearMeasure) (C : ℝ) :
    HasDerivAt (heldPressureKernel P C) (C*P.mu.real univ) 0 ∧
    HasDerivAt (deriv (heldPressureKernel P C)) (-2*C*(∫ s,s⁻¹ ∂P.mu)) 0 := by
  letI := P.finite
  have h₀ : -P.minGap<(0:ℝ) := neg_lt_zero.mpr P.gap_pos
  refine ⟨by simpa using held_pressure_kernel_derivative P C 0 h₀,?_⟩
  have H₁ := inverseGuideMoment_derivative P.mu 1 P.minGap 0 P.gap h₀
  have H₂ := inverseGuideMoment_derivative P.mu 2 P.minGap 0 P.gap h₀
  have A := ((hasDerivAt_id (0:ℝ)).const_mul 2).mul H₁
  have B := ((hasDerivAt_id (0:ℝ)).pow 2).mul H₂
  have D := (((hasDerivAt_const (0:ℝ) (P.mu.real univ)).sub A).add B).const_mul C
  have hU : ∀ᶠ t : ℝ in 𝓝 (0:ℝ),-P.minGap<t := Ioi_mem_nhds h₀
  have hE : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), deriv (heldPressureKernel P C) t =
      C*(P.mu.real univ-2*t*inverseGuideMoment P.mu 1 t+t^2*inverseGuideMoment P.mu 2 t) :=
    hU.mono fun t ht => (held_pressure_kernel_derivative P C t ht).deriv
  have DD := D.congr_of_eventuallyEq hE
  convert DD using 1
  simp [inverseGuideMoment,Nat.cast_one,Nat.cast_ofNat]
  ring

def heldAlignedParallel (P L : PositiveShearMeasure) (C F ε z : ℝ) :=
  (1-ε)*heldPressureKernel P C z+
    ε*heldPressureKernel L (F/L.mu.real univ) z

/-- The specified real divider feeds the two independent measured outputs
without adding a second, unchanged strain path. -/
def heldPolarizationRead (P L : PositiveShearMeasure) (C F ε : ℝ)
    (n h : Strain) (z : ℝ) :=
  polarizationDot (orientationTransmit ε n h) (orientationTransmit ε n h)*
      heldPressureKernel P C z +
    polarizationDot (pressureTransmit ε n h) (pressureTransmit ε n h)*
      heldPressureKernel L (F/L.mu.real univ) z

private theorem scalar_dot_self (c : ℝ) (h : Strain) :
    polarizationDot (fun i => c*h i) (fun i => c*h i)=c^2*polarizationDot h h := by
  unfold polarizationDot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actual_perpendicular_share_reading (P L : PositiveShearMeasure) (C F ε z : ℝ)
    (n h : Strain) (hp : polarizationDot n h=0) (hunit : polarizationDot h h=1) :
    heldPolarizationRead P L C F ε n h z=heldPressureKernel P C z := by
  have H : pressureAxis n h=0 := aligned_response_vanishes_perpendicular 3 n h hp
  have hzero : polarizationDot (0:Strain) 0=0 := by simp [polarizationDot]
  have hU : pressureTransmit ε n h=0 := by
    funext i
    simp [pressureTransmit,H]
  have hG : orientationTransmit ε n h=h := by
    funext i
    simp [orientationTransmit,H]
  unfold heldPolarizationRead
  rw [hU,hG,hunit,hzero,one_mul,zero_mul,add_zero]

theorem actual_parallel_share_reading (P L : PositiveShearMeasure) (C F ε z : ℝ)
    (x y t : ℝ) (hT : x^2+y^2+t^2=1) (hε : 0≤ε) (hε' : ε≤1) :
    let n := strainRay x y t
    let h := fun i => Real.sqrt 3*n i
    heldPolarizationRead P L C F ε n h z=heldAlignedParallel P L C F ε z := by
  intro n h
  have hr : polarizationDot n n=1/3 := by
    unfold n
    rw [real_strain_ray_normSq,hT]
    norm_num
  have hp : pressureAxis n h=h := by
    have H : polarizationDot n h=Real.sqrt 3*polarizationDot n n := by
      unfold polarizationDot h
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    funext i
    unfold pressureAxis alignedPressureReadout
    rw [H,hr]
    unfold h
    ring
  have hunit : polarizationDot h h=1 := by
    unfold h
    rw [scalar_dot_self,hr,Real.sq_sqrt (by norm_num)]
    norm_num
  have hG : orientationTransmit ε n h=(fun i => Real.sqrt (1-ε)*h i) := by
    funext i
    unfold orientationTransmit
    rw [hp]
    ring
  have hU : pressureTransmit ε n h=(fun i => Real.sqrt ε*h i) := by
    unfold pressureTransmit
    rw [hp]
  unfold heldPolarizationRead heldAlignedParallel
  rw [hG,hU,scalar_dot_self (Real.sqrt (1-ε)) h,scalar_dot_self (Real.sqrt ε) h,hunit,Real.sq_sqrt (sub_nonneg.mpr hε'),
    Real.sq_sqrt hε,mul_one,mul_one]

theorem calibrated_share_slopes_and_fourth_order (P L : PositiveShearMeasure) (C F ε : ℝ)
    (hF : C*P.mu.real univ=F) (hw : L.mu.real univ≠0) :
    let Kp := heldPressureKernel P C
    let Kl := heldAlignedParallel P L C F ε
    let χ := C*(∫ s,s⁻¹ ∂P.mu)
    let χℓ := ∫ s,s⁻¹ ∂L.mu
    let wℓ := L.mu.real univ
    let γp := deriv (deriv Kp) 0/4
    let γl := deriv (deriv Kl) 0/4
    Kp 0=0 ∧ Kl 0=0 ∧ HasDerivAt Kp F 0 ∧ HasDerivAt Kl F 0 ∧
      χ= -2*γp ∧ 2*(γl-γp)=ε*(χ-F*χℓ/wℓ) := by
  intro Kp Kl χ χℓ wℓ γp γl
  have hL : (F/wℓ)*L.mu.real univ=F := div_mul_cancel₀ F hw
  obtain ⟨hPD,hPDD⟩ := held_pressure_kernel_two_derivatives P C
  obtain ⟨hLD,hLDD⟩ := held_pressure_kernel_two_derivatives L (F/wℓ)
  have hD := (hPD.const_mul (1-ε)).add (hLD.const_mul ε)
  rw [hF,hL,show (1-ε)*F+ε*F=F by ring] at hD
  have hDD := (hPDD.const_mul (1-ε)).add (hLDD.const_mul ε)
  have hDE : (fun z => (1-ε)*deriv Kp z+ε*deriv (heldPressureKernel L (F/wℓ)) z) =ᶠ[𝓝 (0:ℝ)]
      deriv Kl := by
    have hp : -P.minGap<(0:ℝ) := neg_lt_zero.mpr P.gap_pos
    have hl : -L.minGap<(0:ℝ) := neg_lt_zero.mpr L.gap_pos
    filter_upwards [Ioi_mem_nhds hp,Ioi_mem_nhds hl] with z hz hzl
    change _=deriv (heldAlignedParallel P L C F ε) z
    rw [show wℓ=L.mu.real univ by rfl]
    have D := ((held_pressure_kernel_derivative P C z hz).const_mul (1-ε)).add
      ((held_pressure_kernel_derivative L (F/L.mu.real univ) z hzl).const_mul ε)
    rw [show deriv (heldAlignedParallel P L C F ε) z = _ from D.deriv,
      (held_pressure_kernel_derivative P C z hz).deriv,
      (held_pressure_kernel_derivative L (F/L.mu.real univ) z hzl).deriv]
  have H := (hDD.congr_of_eventuallyEq hDE.symm).deriv
  change deriv (deriv Kl) 0 = _ at H
  refine ⟨by simp [Kp,heldPressureKernel],by simp [Kl,heldAlignedParallel,heldPressureKernel],
    hF ▸ hPD,hD,?_ ,?_⟩
  · dsimp only [γp,χ,Kp]
    rw [hPDD.deriv]
    ring
  · dsimp only [γl,γp,χ,χℓ]
    rw [H,show deriv (deriv Kp) 0 = _ from hPDD.deriv]
    ring

theorem same_quiet_screen_share_fraction (F J Kh n w : ℝ) (D : ℕ)
    (hF : 0<F) (hJ : 0<J) (hScreen : n*J=2*F*Kh)
    (hLevels : w=(D:ℝ)/(4*Real.pi)) :
    n=2*F*Kh/J ∧ n*w/(3*F)=(D:ℝ)*Kh/(6*Real.pi*J) := by
  have hn : n=2*F*Kh/J := (eq_div_iff hJ.ne').2 hScreen
  refine ⟨hn,?_⟩
  rw [hn,hLevels]
  field_simp [hF.ne',hJ.ne',Real.pi_ne_zero]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem original_pair_and_pressure_calibrated_readings (S : SpectralPort ι)
    (M x a b δ y ε : ℝ) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hy : 0<y) (z : ℝ) (hz : 0≤z) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let L := actualShiftedQuartetPressureLine y a b hy ha hb
    let F := M*guideWorkJ S.dynamics x a b/(4*Real.pi)
    let C := M/(32*Real.pi^2)
    let w := L.mu.real univ
    heldPressureKernel P C z=pairKernelZ S.dynamics M x a b z ∧
    heldAlignedParallel P L C F ε z =
      (1-ε)*pairKernelZ S.dynamics M x a b z+ε*F*z*(L.response z/w) ∧
    C*P.mu.real univ=F ∧ w=1/(4*Real.pi) := by
  intro P L F C w
  have hPair : heldPressureKernel P C z=pairKernelZ S.dynamics M x a b z := by
    rw [pairKernel_single_shear_measure S M x a b δ z hx hd hg hz]
    unfold heldPressureKernel
    ring
  have hF : C*P.mu.real univ=F := by
    unfold P C F
    rw [mixed_exposure_mass_eq_guide S x a b δ hx ha hb hd hg]
    field_simp [Real.pi_ne_zero]
    ring
  have hW : w=1/(4*Real.pi) := by
    unfold w L
    rw [(actual_shifted_quartet_measure_moments y a b hy ha hb).1,
      (true_quartet_static_and_moment_ratio y a b 1 hy ha hb (by norm_num)).1]
  refine ⟨hPair,?_,hF,hW⟩
  unfold heldAlignedParallel
  rw [hPair,heldPressureKernel]
  ring

#print axioms held_pressure_kernel_two_derivatives
#print axioms actual_perpendicular_share_reading
#print axioms actual_parallel_share_reading
#print axioms calibrated_share_slopes_and_fourth_order
#print axioms same_quiet_screen_share_fraction
#print axioms original_pair_and_pressure_calibrated_readings
end SAQG.Full.Dynamics.PressureShare
