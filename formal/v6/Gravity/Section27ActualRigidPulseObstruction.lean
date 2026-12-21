import Gravity.Section27OriginalPulseAssembly
import Mathlib.Analysis.Calculus.DerivativeTest

/-! The original rigid-screen obstruction and forced mean on the exact
compact quiet screen, without postulating vanishing integral of curvature
or an analytic atlas Green identity. Compare to the constructed centered
solution and use both extrema of the difference. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter Function MeasureTheory Complex InnerProductSpace Laplacian
open scoped ContDiff Topology
namespace SAQG.Full.Gravity.ProductScreen

private theorem local_min_second_nonnegative {f : ℝ→ℝ} {a : ℝ}
    (hm : IsLocalMin f a) (hs : ContDiffAt ℝ 2 f a) :
    0≤deriv (deriv f) a := by
  by_contra! hn
  have H := isLocalMax_of_deriv_deriv_neg hn hm.deriv_eq_zero hs.continuousAt
  have E : f =ᶠ[𝓝 a] (fun _ : ℝ=>f a) := by
    filter_upwards [hm,H] with x hx hX
    exact le_antisymm hX hx
  have Z := E.deriv.deriv_eq
  change deriv (deriv f) a = deriv (deriv (fun _ : ℝ => f a)) a at Z
  have hconst : deriv (fun _ : ℝ=>f a) = (fun _ : ℝ=>0) := funext (fun x=>deriv_const x _)
  rw [hconst,deriv_const] at Z
  linarith only [Z,hn]

private theorem screen_shift_twice (x : ℝ×ℝ) (i : SIndices) (s t : ℝ) :
    shiftScreen (shiftScreen x i s) i t=shiftScreen x i (s+t) := by
  fin_cases i <;> simp [shiftScreen,add_assoc]

private theorem screen_line_smooth (x : ℝ×ℝ) (i : SIndices) :
    ContDiff ℝ 2 (shiftScreen x i) := by
  fin_cases i
  · change ContDiff ℝ 2 (fun t : ℝ=>(x.1+t,x.2))
    fun_prop
  · change ContDiff ℝ 2 (fun t : ℝ=>(x.1,x.2+t))
    fun_prop

private theorem pure_second_partial_along_line (f : (ℝ×ℝ)→ℝ) (x : ℝ×ℝ) (i : SIndices) :
    partialScreen (fun q=>partialScreen f q i) x i=
      deriv (deriv (f ∘ shiftScreen x i)) 0 := by
  unfold partialScreen
  simp only [screen_shift_twice]
  have he (s : ℝ) :
      deriv (fun t=>f (shiftScreen x i (s+t))) 0=deriv (f ∘ shiftScreen x i) s := by
    simpa only [add_zero,comp_apply] using (deriv_comp_const_add (f ∘ shiftScreen x i) s 0)
  simp_rw [he]

theorem actual_cartesian_laplacian_nonnegative_at_min {f : (ℝ×ℝ)→ℝ} {q : ℝ×ℝ}
    (hm : IsLocalMin f q) (hs : ContDiffAt ℝ 2 f q) :
    0≤capEuclideanLaplacian f q := by
  have hv (i : SIndices) : 0≤partialScreen (fun x=>partialScreen f x i) q i := by
    rw [pure_second_partial_along_line]
    have e : shiftScreen q i 0=q := by fin_cases i <;> simp [shiftScreen]
    have h := (screen_line_smooth q i).continuous.continuousAt (x:=(0:ℝ))
    have T : Tendsto (shiftScreen q i) (𝓝 0) (𝓝 q) := by
      simpa only [e] using h.tendsto
    have hm' : IsLocalMin (f ∘ shiftScreen q i) 0 := by
      change ∀ᶠ t in 𝓝 0, f (shiftScreen q i 0)≤f (shiftScreen q i t)
      rw [e]
      exact T hm
    exact local_min_second_nonnegative hm'
      ((e.symm ▸ hs).comp 0 (screen_line_smooth q i).contDiffAt)
  exact add_nonneg (hv 0) (hv 1)

private theorem actual_laplacian_subtract_contrast {f g : (ℝ×ℝ)→ℝ} {q : ℝ×ℝ}
    (hf : ContDiffAt ℝ 2 f q) (hg : ContDiffAt ℝ 2 g q) :
    capEuclideanLaplacian (fun x=>f x-g x) q=
      capEuclideanLaplacian f q-capEuclideanLaplacian g q := by
  let C := Complex.equivRealProdCLM
  let z := C.symm q
  have E : C z=q := C.apply_symm_apply q
  have hf' : ContDiffAt ℝ 2 f (C z) := E.symm ▸ hf
  have hg' : ContDiffAt ℝ 2 g (C z) := E.symm ▸ hg
  have A := actual_cartesian_laplacian_eq_complex z hf'
  have B := actual_cartesian_laplacian_eq_complex z hg'
  have C₀ := actual_cartesian_laplacian_eq_complex z (hf'.sub hg')
  have D := ((hf'.comp z C.contDiff.contDiffAt).laplacian_sub (hg'.comp z C.contDiff.contDiffAt))
  change Δ ((fun x=>f x-g x) ∘ Complex.equivRealProdCLM) z=
    Δ (f ∘ Complex.equivRealProdCLM) z-Δ (g ∘ Complex.equivRealProdCLM) z at D
  rw [C₀,A,B] at D
  simpa only [show Complex.equivRealProdCLM z=q from E] using D

private theorem actual_nonnegative_constant_source_at_min
    (F : ℝ) (hF : 0<F) (U : ActualContinuousHeight) (c : ℝ)
    (hSmooth : ∀ j q,q∈actualConformalParameterDomain j→
      ContDiffAt ℝ 2 (actualConformalHeight j U) q)
    (h : ∀ j q,q∈actualConformalParameterDomain j→
      -F*capEuclideanLaplacian (actualConformalHeight j U) q=actualConformalQuietWeight j q*c) :
    c≤0 := by
  let _ := CoverPoincare.actual_four_core_screen_compact
  let _ := CoverPoincare.actual_four_core_screen_connected
  obtain ⟨p,_,hMin⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set FourCoreScreen).Nonempty) U.continuous.continuousOn
  obtain ⟨j,V,read,_,hpV,_,map,inv⟩ := actual_quiet_conformal_open_readback_at_every_point p
  let q := read p
  have hq : q∈actualConformalParameterDomain j := map hpV
  have m : IsLocalMin (actualConformalHeight j U) q := by
    change ∀ᶠ x in 𝓝 q,U (actualConformalChartToScreen j q)≤U (actualConformalChartToScreen j x)
    rw [inv p hpV]
    exact Eventually.of_forall (fun x=>hMin (mem_univ (actualConformalChartToScreen j x)))
  have nz := actual_quiet_conformal_weight_positive j hq
  have he := h j q hq
  have qn := actual_cartesian_laplacian_nonnegative_at_min m (hSmooth j q hq)
  have e : actualConformalQuietWeight j q*c≤0 :=
    he ▸ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hF.le) qn
  exact nonpos_of_mul_nonpos_right e nz

/-- In the actual closed screen every classical solution with a spatially
constant subtraction must subtract precisely the measured quiet mean.
This also proves the necessity of the area equation, not just sufficiency
of a convenient choice. The constructed comparison uses the same P. -/
theorem original_actual_closed_screen_forces_quiet_mean
    (I : Set ℝ) (Io : IsOpen I) (F : ℝ) (hF : 0<F)
    (P : ActualPulseOnScreen) (Ps : ActualTimeNativeSmooth I P)
    (t : ℝ) (ht : t∈I) (m : ℝ) (U : ActualContinuousHeight)
    (Us : ∀ j q,q∈actualConformalParameterDomain j→ContDiffAt ℝ 2 (actualConformalHeight j U) q)
    (Ueq : ∀ j q,q∈actualConformalParameterDomain j →
      -F*capEuclideanLaplacian (actualConformalHeight j U) q=
        actualConformalQuietWeight j q*(actualPulseCoordinatePullback j P (t,q)-m)) :
    m=actualMeasuredPulseMean P t := by
  obtain ⟨H,Hs⟩ := original_actual_general_same_screen_joint_pde F P I Io Ps
  have Hcart := actual_physical_poisson_is_original_cartesian I F hF P H Hs
  let V : ActualContinuousHeight := ⟨fun x=>H (t,x),actual_pulse_continuous_slice I H Hcart.continuous ht⟩
  have Vs (j q) (hq : q∈actualConformalParameterDomain j) :
      ContDiffAt ℝ 2 (actualConformalHeight j V) q :=
    (Hcart.smoothAt j t ht q hq).comp q (contDiff_const.prodMk contDiff_id).contDiffAt
  let D : ActualContinuousHeight := U-V
  let E : ActualContinuousHeight := V-U
  let c := actualMeasuredPulseMean P t-m
  have Ds (j q) (hq : q∈actualConformalParameterDomain j) :
      ContDiffAt ℝ 2 (actualConformalHeight j D) q := (Us j q hq).sub (Vs j q hq)
  have Es (j q) (hq : q∈actualConformalParameterDomain j) :
      ContDiffAt ℝ 2 (actualConformalHeight j E) q := (Vs j q hq).sub (Us j q hq)
  have eqD (j q) (hq : q∈actualConformalParameterDomain j) :
      -F*capEuclideanLaplacian (actualConformalHeight j D) q=actualConformalQuietWeight j q*c := by
    change -F*capEuclideanLaplacian (fun x=>actualConformalHeight j U x-actualConformalHeight j V x) q=_
    rw [actual_laplacian_subtract_contrast (Us j q hq) (Vs j q hq),mul_sub]
    have K : -F*capEuclideanLaplacian (actualConformalHeight j V) q=
        actualConformalQuietWeight j q*(actualPulseCoordinatePullback j P (t,q)-actualMeasuredPulseMean P t) :=
      Hcart.equation j t ht q hq
    rw [Ueq j q hq,K]
    dsimp only [c]
    ring
  have eqE (j q) (hq : q∈actualConformalParameterDomain j) :
      -F*capEuclideanLaplacian (actualConformalHeight j E) q=actualConformalQuietWeight j q*(-c) := by
    change -F*capEuclideanLaplacian (fun x=>actualConformalHeight j V x-actualConformalHeight j U x) q=_
    rw [actual_laplacian_subtract_contrast (Vs j q hq) (Us j q hq),mul_sub]
    have K : -F*capEuclideanLaplacian (actualConformalHeight j V) q=
        actualConformalQuietWeight j q*(actualPulseCoordinatePullback j P (t,q)-actualMeasuredPulseMean P t) :=
      Hcart.equation j t ht q hq
    rw [Ueq j q hq,K]
    dsimp only [c]
    ring
  have a := actual_nonnegative_constant_source_at_min F hF D c Ds eqD
  have b := actual_nonnegative_constant_source_at_min F hF E (-c) Es eqE
  dsimp only [c] at a b
  linarith only [a,b]

theorem original_actual_rigid_screen_no_positive_total_source
    (I : Set ℝ) (Io : IsOpen I) (F : ℝ) (hF : 0<F)
    (P : ActualPulseOnScreen) (Ps : ActualTimeNativeSmooth I P)
    (t : ℝ) (ht : t∈I) (mass : 0<actualMeasuredPulseMean P t) :
    ¬∃ U : ActualContinuousHeight,
      (∀ j q,q∈actualConformalParameterDomain j→ContDiffAt ℝ 2 (actualConformalHeight j U) q) ∧
      ∀ j q,q∈actualConformalParameterDomain j→
        -F*capEuclideanLaplacian (actualConformalHeight j U) q=
          actualConformalQuietWeight j q*actualPulseCoordinatePullback j P (t,q) := by
  rintro ⟨U,Us,Ueq⟩
  have e := original_actual_closed_screen_forces_quiet_mean I Io F hF P Ps t ht 0 U Us
    (fun j q hq=>by simpa only [sub_zero] using Ueq j q hq)
  exact mass.ne' e.symm

#print axioms actual_cartesian_laplacian_nonnegative_at_min
#print axioms original_actual_closed_screen_forces_quiet_mean
#print axioms original_actual_rigid_screen_no_positive_total_source
end SAQG.Full.Gravity.ProductScreen
