import Gravity.Section27PillowSameMean
import Gravity.Section27PillowExteriorReadback

/-! Literal Haar fundamental cells and signed affine area on the original
pillow torus. The coefficient is the actual coordinate Jacobian 32⁻²,
valid for all nonnegative measurable spatial tests, not just profiles. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
open Set MeasureTheory
open scoped ENNReal
open SAQG.Gravity.Section27Fourier
namespace SAQG.Full.Gravity.ProductScreen

local instance pillowAffineCircleVolume : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

def pillowWrapPair (q : ℝ×ℝ) : UnitAddTorus (Fin 2) := wrap ![q.1,q.2]

def pillowHaarCell (c : ℝ×ℝ) : Set (ℝ×ℝ) :=
  Ioc (c.1-1/2) (c.1+1/2) ×ˢ Ioc (c.2-1/2) (c.2+1/2)

theorem pillow_haar_cell_measurable (c : ℝ×ℝ) : MeasurableSet (pillowHaarCell c) :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem pillow_wrap_pair_measurable : Measurable pillowWrapPair := by
  apply Measurable.of_eval
  intro i
  fin_cases i <;> unfold pillowWrapPair wrap
  · exact AddCircle.measurable_mk'.comp measurable_fst
  · exact AddCircle.measurable_mk'.comp measurable_snd

theorem actual_pillow_haar_cell_lintegral (g : UnitAddTorus (Fin 2)→ℝ≥0∞) (c : ℝ×ℝ) :
    (∫⁻ z,g z) = ∫⁻ q in pillowHaarCell c,g (pillowWrapPair q) := by
  let a : Plane := fun i=>if i=0 then c.1-1/2 else c.2-1/2
  let e : Plane ≃ᵐ (ℝ×ℝ) := MeasurableEquiv.finTwoArrow
  have Be : {x : Plane | ∀ i, x i∈Ioc (a i) (a i+1)} = e ⁻¹' pillowHaarCell c := by
    ext x
    simp [a,pillowHaarCell,e,Fin.forall_fin_two]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;>
      exact ⟨⟨h₁,by linarith⟩,⟨h₃,by linarith⟩⟩
  have T := UnitAddTorus.lintegral_preimage g a
  change (∫⁻ z,g z) = ∫⁻ x in {x : Plane | ∀ i, x i∈Ioc (a i) (a i+1)},g (wrap x) at T
  rw [T,Be,←lintegral_indicator ((pillow_haar_cell_measurable c).preimage e.measurable),
    ←lintegral_indicator (pillow_haar_cell_measurable c)]
  have EP : MeasurePreserving e (volume : Measure Plane) (volume : Measure (ℝ×ℝ)) :=
    volume_preserving_finTwoArrow ℝ
  rw [EP.lintegral_map_equiv _ e]
  apply lintegral_congr
  intro x
  have hx : pillowWrapPair (e x)=wrap x := by
    ext i
    fin_cases i <;> rfl
  by_cases h : e x∈pillowHaarCell c
  · rw [indicator_of_mem (show x∈e ⁻¹' pillowHaarCell c from h),indicator_of_mem h,hx]
  · rw [indicator_of_notMem (show x∉e ⁻¹' pillowHaarCell c from h),indicator_of_notMem h]

def pillowSignedChartLinear (sx sy : Bool) : (ℝ×ℝ)→L[ℝ](ℝ×ℝ) :=
  ((sheetSign sx/32) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((sheetSign sy/32) • ContinuousLinearMap.snd ℝ ℝ ℝ)

def pillowSignedChart (c : ℝ×ℝ) (sx sy : Bool) (q : ℝ×ℝ) : ℝ×ℝ :=
  c+pillowSignedChartLinear sx sy q

theorem pillow_signed_chart_coordinates (c : ℝ×ℝ) (sx sy : Bool) (q : ℝ×ℝ) :
    pillowSignedChart c sx sy q=(c.1+sheetSign sx*q.1/32,c.2+sheetSign sy*q.2/32) := by
  ext <;> simp [pillowSignedChart,pillowSignedChartLinear,div_eq_mul_inv] <;> ring

theorem pillow_signed_chart_injective (c : ℝ×ℝ) (sx sy : Bool) :
    Function.Injective (pillowSignedChart c sx sy) := by
  intro q r h
  rw [pillow_signed_chart_coordinates,pillow_signed_chart_coordinates] at h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply Prod.ext
  · cases sx <;> simp [sheetSign] at h₁ <;> linarith
  · cases sy <;> simp [sheetSign] at h₂ <;> linarith

theorem pillow_signed_chart_hasFDerivAt (c : ℝ×ℝ) (sx sy : Bool) (q : ℝ×ℝ) :
    HasFDerivAt (pillowSignedChart c sx sy) (pillowSignedChartLinear sx sy) q :=
  (pillowSignedChartLinear sx sy).hasFDerivAt.const_add c

theorem pillow_signed_chart_abs_det (sx sy : Bool) :
    |(pillowSignedChartLinear sx sy).det|=(1:ℝ)/1024 := by
  rw [actual_planar_linear_det]
  cases sx <;> cases sy <;> norm_num [pillowSignedChartLinear,sheetSign]

theorem actual_pillow_lintegral_signed_affine_image
    (c : ℝ×ℝ) (sx sy : Bool) {S : Set (ℝ×ℝ)} (hS : MeasurableSet S)
    (f : (ℝ×ℝ)→ℝ≥0∞) :
    (∫⁻ p in pillowSignedChart c sx sy '' S,f p) =
      ENNReal.ofReal (1/1024)*(∫⁻ q in S,f (pillowSignedChart c sx sy q)) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun q _=>(pillow_signed_chart_hasFDerivAt c sx sy q).hasFDerivWithinAt)
    (pillow_signed_chart_injective c sx sy).injOn]
  simp only [pillow_signed_chart_abs_det]
  exact lintegral_const_mul' _ _ (by simp)

#print axioms actual_pillow_haar_cell_lintegral
#print axioms pillow_signed_chart_coordinates
#print axioms pillow_signed_chart_injective
#print axioms pillow_signed_chart_hasFDerivAt
#print axioms pillow_signed_chart_abs_det
#print axioms actual_pillow_lintegral_signed_affine_image
end SAQG.Full.Gravity.ProductScreen
