import Gravity.Section27ActualPulseDevelopment
import Gravity.Section27PillowArbitraryPhysicalPDE
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! The solved one-physical-screen Poisson equation is transported
from the actual pillow proof's normalized cap parameter to the
literal Cartesian conformal coordinates of the four-dimensional
tensor implementation. No second height is chosen. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Filter Function MeasureTheory Complex InnerProductSpace Laplacian
open scoped ContDiff Topology
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier EdgeChart

local instance actualPulseTransportMeasure : MeasurableSpace FourCoreScreen := borel FourCoreScreen

private theorem shiftScreen_cornerScale (c : ℝ) (z : ℝ×ℝ) (i : SIndices) (t : ℝ) :
    cornerScale c (shiftScreen z i t)=shiftScreen (cornerScale c z) i (c*t) := by
  fin_cases i <;> simp [shiftScreen,cornerScale,mul_add]

private theorem partial_cornerScale (c : ℝ) (f : (ℝ×ℝ)→ℝ) (z : ℝ×ℝ) (i : SIndices) :
    partialScreen (f ∘ cornerScale c) z i=c*partialScreen f (cornerScale c z) i := by
  unfold partialScreen
  simp only [comp_apply,shiftScreen_cornerScale]
  rw [deriv_comp_mul_left c (fun s=>f (shiftScreen (cornerScale c z) i s)) 0]
  simp

theorem actual_pulse_cartesian_laplacian_cornerScale
    (c : ℝ) (f : (ℝ×ℝ)→ℝ) (z : ℝ×ℝ) :
    capEuclideanLaplacian (f ∘ cornerScale c) z=
      c^2*capEuclideanLaplacian f (cornerScale c z) := by
  have h (i : SIndices) :
      partialScreen (fun x=>partialScreen (f ∘ cornerScale c) x i) z i=
        c^2*partialScreen (fun x=>partialScreen f x i) (cornerScale c z) i := by
    simp_rw [partial_cornerScale]
    unfold partialScreen
    simp only [shiftScreen_cornerScale,deriv_const_mul_field]
    rw [deriv_comp_mul_left c (fun s=>deriv (fun r=>f (shiftScreen
      (shiftScreen (cornerScale c z) i s) i r)) 0) 0]
    simp [pow_two,mul_assoc]
  simp [capEuclideanLaplacian,s2,h,mul_add]

private theorem actual_conformal_pullback_c2 (I : Set ℝ) (H : ActualPulseOnScreen)
    (S : ActualTimeNativeSmooth I H) (j : ActualQuietConformalCoordinate)
    {t : ℝ} (ht : t∈I) {q : ℝ×ℝ} (hq : q∈actualConformalParameterDomain j) :
    ContDiffAt ℝ 2 (actualPulseCoordinatePullback j H) (t,q) := by
  cases j with
  | flat s => exact (S (.flat s) t ht q hq).of_le (by simp)
  | edge axis side => exact (S (.edge axis side) t ht q hq).of_le (by simp)
  | weld w => exact (S (.weld w) t ht q hq).of_le (by simp)
  | cap w e he =>
    let B : ℝ×(ℝ×ℝ)→ℝ×(ℝ×ℝ) := fun a=>(a.1,actualCapIsothermalEquiv.symm a.2)
    have Bs : ContDiff ℝ ∞ B := contDiff_fst.prodMk (actual_cap_iso_inverse_smooth.comp contDiff_snd)
    have hTarget : q∈e.target := hq.1
    have hn : actualCapIsothermalEquiv.symm q∈actualScalarChartDomain (.cap w) := by
      rw [←actual_local_cap_iso_inverse_agrees e he hTarget]
      exact hq.2
    have K := (S (.cap w) t ht _ hn).comp (t,q) Bs.contDiffAt
    refine (K.of_le (show (2:WithTop ℕ∞)≤∞ by simp)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt (e.open_target.mem_nhds hTarget)] with a ha
    change H (a.1,actualScalarChartToScreen (.cap w) (e.symm a.2))=
      H (a.1,actualScalarChartToScreen (.cap w) (actualCapIsothermalEquiv.symm a.2))
    rw [actual_local_cap_iso_inverse_agrees e he ha]

private theorem actual_pulse_c2_spatial_slice {g : ℝ×(ℝ×ℝ)→ℝ} {t : ℝ} {z : ℝ×ℝ}
    (h : ContDiffAt ℝ 2 g (t,z)) : ContDiffAt ℝ 2 (fun y=>g (t,y)) z :=
  h.comp z (contDiff_const.prodMk contDiff_id).contDiffAt

private theorem actual_pulse_branch_pair_eq (z : ℂ) :
    branchPair z=Complex.equivRealProdCLM z := rfl

private theorem actual_pulse_scaled_cap_matches (H : ActualPulseOnScreen)
    (w : Bool×Bool) (e : OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ))
    (he : (e : (ℝ×ℝ)→(ℝ×ℝ))=isothermalCapChart)
    (t : ℝ) (z : ℂ) (hz : cornerScale isoWeldScale (branchPair z)∈e.target) :
    generalPillowCapOutput H w (t,z)=actualPulseCoordinatePullback (.cap w e he) H
      (t,cornerScale isoWeldScale (branchPair z)) := by
  change H (t,capCartesianToScreen w
    (actualCapIsothermalEquiv.symm (cornerScale isoWeldScale (branchPair z)))) =
    H (t,capCartesianToScreen w (e.symm (cornerScale isoWeldScale (branchPair z))))
  rw [actual_local_cap_iso_inverse_agrees e he hz]

private theorem cap_scaled_laplacian_to_native {I : Set ℝ} {F : ℝ}
    (hF : 0<F) {P H : ActualPulseOnScreen} (h : ActualGeneralPhysicalPoisson I F P H)
    (w : Bool×Bool) (e : OpenPartialHomeomorph (ℝ×ℝ) (ℝ×ℝ))
    (he : (e : (ℝ×ℝ)→(ℝ×ℝ))=isothermalCapChart) {t : ℝ} (ht : t∈I) {q : ℝ×ℝ}
    (hq : q∈actualConformalParameterDomain (.cap w e he)) :
    -F*capEuclideanLaplacian (fun x=>actualPulseCoordinatePullback (.cap w e he) H (t,x)) q=
      actualConformalQuietWeight (.cap w e he) q*
        (actualPulseCoordinatePullback (.cap w e he) P (t,q)-actualMeasuredPulseMean P t) := by
  let z := actualPillowNativeToScaledIso (e.symm q)
  let f := fun x=>actualPulseCoordinatePullback (.cap w e he) H (t,x)
  let c := isoWeldScale
  let y : ℝ×ℝ := branchPair z
  have I₀ : actualPillowIsoPoint w z=e.symm q :=
    actual_pillow_native_scaled_iso_left_inverse w (e.symm q)
  have I₁ : cornerScale c y=q := by
    have E := congrArg isothermalCapChart I₀
    change isothermalCapChart (actualCapIsothermalEquiv.symm (cornerScale c y))=
      isothermalCapChart (e.symm q) at E
    rw [show isothermalCapChart (actualCapIsothermalEquiv.symm (cornerScale c y))=
        cornerScale c y from actualCapIsothermalEquiv.apply_symm_apply _,
      ←he,e.right_inv hq.1] at E
    exact E
  have B : ‖z‖<resolvedCutoffSquare := actual_pillow_native_scaled_iso_inside _ hq.2
  have E : (fun x=>generalPillowCapOutput H w (t,x)) =ᶠ[𝓝 z]
      ((f ∘ cornerScale c) ∘ Complex.equivRealProdCLM) := by
    have S : Continuous (cornerScale c ∘ branchPair) := by
      have hs : Continuous (cornerScale c) := by unfold cornerScale; fun_prop
      exact hs.comp (Complex.continuous_re.prodMk Complex.continuous_im)
    have T : (cornerScale c ∘ branchPair) z∈e.target := by
      change cornerScale c y∈e.target
      rw [I₁]
      exact hq.1
    filter_upwards [S.continuousAt (e.open_target.mem_nhds T)] with a ha
    exact actual_pulse_scaled_cap_matches H w e he t a ha
  have fs : ContDiffAt ℝ 2 f q :=
    actual_pulse_c2_spatial_slice (actual_conformal_pullback_c2 I H h.nativeSmooth (.cap w e he) ht hq)
  have hs : ContDiff ℝ 2 (cornerScale c) := by unfold cornerScale; fun_prop
  have fscaled : ContDiffAt ℝ 2 (f ∘ cornerScale c) (Complex.equivRealProdCLM z) := by
    change ContDiffAt ℝ 2 (f ∘ cornerScale c) y
    exact (I₁.symm ▸ fs).comp y hs.contDiffAt
  have D := (h.cap t ht w z B).2
  rw [(laplacian_congr_nhds E).eq_of_nhds,
    actual_cartesian_laplacian_eq_complex z fscaled,←actual_pulse_branch_pair_eq,
    actual_pulse_cartesian_laplacian_cornerScale,I₁] at D
  change c^2*capEuclideanLaplacian f q=actualGeneralPillowIsoSource F P w (t,z) at D
  unfold actualGeneralPillowIsoSource at D
  dsimp only at D
  rw [I₀] at D
  let M := actualMeasuredPulseMean P t
  let read := actualPulseCoordinatePullback (.cap w e he) P (t,q)
  let weight := actualConformalQuietWeight (.cap w e he) q
  change c^2*capEuclideanLaplacian f q= -((read-M)/F)*(c^2*weight) at D
  change -F*capEuclideanLaplacian f q=weight*(read-M)
  have F0 := hF.ne'
  have c0 := (isoWeldScale_pos : 0<c).ne'
  field_simp [F0] at D
  have K : c^2*(-F*capEuclideanLaplacian f q)=c^2*(weight*(read-M)) := by
    linear_combination -D
  exact mul_left_cancel₀ (pow_ne_zero _ c0) K

/-- Exact differential normalization of the same H, not an existence
assumption or a re-solve with a different measure. -/
theorem actual_physical_poisson_is_original_cartesian
    (I : Set ℝ) (F : ℝ) (hF : 0<F) (P H : ActualPulseOnScreen)
    (h : ActualGeneralPhysicalPoisson I F P H) :
    ActualJointQuietCartesianContrast I F P H := by
  refine ⟨h.continuous,fun j t ht q hq=>actual_conformal_pullback_c2 I H h.nativeSmooth j ht hq,?_⟩
  intro j t ht q hq
  let z : ℂ := Complex.equivRealProdCLM.symm q
  have R : branchPair z=q := Complex.equivRealProdCLM.apply_symm_apply q
  have Q : Complex.equivRealProdCLM z=q := R
  have fs : ContDiffAt ℝ 2 (fun x=>actualPulseCoordinatePullback j H (t,x)) q :=
    actual_pulse_c2_spatial_slice (actual_conformal_pullback_c2 I H h.nativeSmooth j ht hq)
  have hc : ContDiffAt ℝ 2 (fun x=>actualPulseCoordinatePullback j H (t,x))
      (Complex.equivRealProdCLM z) := by rwa [Q]
  have L := actual_cartesian_laplacian_eq_complex z hc
  rw [Q] at L
  cases j with
  | cap w e he => exact cap_scaled_laplacian_to_native hF h w e he ht hq
  | flat s =>
    have Q' : branchPair z∈actualScalarChartDomain (.flat s) := R ▸ hq
    have Z := (h.flat t ht s z Q'.1.1 Q'.1.2 Q'.2).2
    change Δ ((fun x=>actualPulseCoordinatePullback (.flat s) H (t,x)) ∘
      Complex.equivRealProdCLM) z=generalPillowContrast F P (t,concreteFlatSheet s (branchPair z)) at Z
    rw [L,R] at Z
    rw [Z]
    change -F*(-(actualPulseCoordinatePullback (.flat s) P (t,q)-
      actualMeasuredPulseMean P t)/F)=1*_
    field_simp [hF.ne']
  | edge axis side =>
    have E : branchPair z∈safeEdgeDomain axis side := R ▸ hq
    have Z := (h.edge t ht axis side z E).2
    change Δ ((fun x=>actualPulseCoordinatePullback (.edge axis side) H (t,x)) ∘
      Complex.equivRealProdCLM) z=generalPillowContrast F P (t,edgeIntoQuiet axis side (branchPair z)) at Z
    rw [L,R] at Z
    rw [Z]
    change -F*(-(actualPulseCoordinatePullback (.edge axis side) P (t,q)-
      actualMeasuredPulseMean P t)/F)=1*_
    field_simp [hF.ne']
  | weld w =>
    have E : branchPair z∈OldWeldAnnulus := R ▸ hq
    have Z := (h.weld t ht w z E).2
    change Δ ((fun x=>actualPulseCoordinatePullback (.weld w) H (t,x)) ∘
      Complex.equivRealProdCLM) z=generalPillowWeldSource F P w (t,z) at Z
    rw [L] at Z
    rw [Z]
    unfold generalPillowWeldSource generalPillowContrast
    dsimp only
    rw [R]
    change -F*(oldWeldChartWeight q*(-(actualPulseCoordinatePullback (.weld w) P (t,q)-
      actualMeasuredPulseMean P t)/F))=oldWeldChartWeight q*_
    field_simp [hF.ne']

#print axioms actual_pulse_cartesian_laplacian_cornerScale
#print axioms actual_physical_poisson_is_original_cartesian
end SAQG.Full.Gravity.ProductScreen
