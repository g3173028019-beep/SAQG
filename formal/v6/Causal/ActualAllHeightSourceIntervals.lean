import Causal.ActualAllHeightPoleRows
import Causal.ActualSubdivisionDefect

/-! The actual registered pole rows produce the manuscript's
source mixed coefficient and the interval with its actual height clock.
The exterior strict branch is checked separately from this scalar
elimination; no endpoint phase or arbitrary-cut equivalence is assumed. -/
namespace SAQG.Causal.FacetTransport
noncomputable section
set_option maxHeartbeats 450000

def actualFiniteHeightStep (x y c : ℝ) (hx : 0<x) (W : x<y) (hc : 0<c) : StepGeometry ℝ where
  x := x
  y := y
  x_pos := hx
  ordered := W
  __ := sourceReferenceStep c hc

private theorem actual_finite_height_step_a (x y c : ℝ) (hx : 0<x) (W : x<y) (hc : 0<c) :
    (actualFiniteHeightStep x y c hx W hc).a=heightMetricA := by
  exact (actual_source_reference_a c hc).trans actual_height_source_a.symm

theorem actual_finite_height_step_volume (x y c : ℝ) (hx : 0<x) (W : x<y) (hc : 0<c) :
    (actualFiniteHeightStep x y c hx W hc).volume*(actualFiniteHeightStep x y c hx W hc).D =
      √referenceCellVolumeSquare*(y-x) := by
  have D : (sourceReferenceStep c hc).D=(sourceReferenceStep c hc).sqrtA := by
    change _*((2:ℝ)-1)=_
    norm_num
  change (sourceReferenceStep c hc).volume*((sourceReferenceStep c hc).sqrtA*(y-x))=_
  rw [← mul_assoc,← D,actual_source_reference_volume_times_d]

theorem actual_finite_height_step_L (x y c : ℝ) (hx : 0<x) (W : x<y) (hc : 0<c) :
    (actualFiniteHeightStep x y c hx W hc).L=heightL x y := by
  unfold StepGeometry.L heightL
  rw [actual_finite_height_step_a]
  rfl

theorem actual_finite_height_step_H (x y c : ℝ) (hx : 0<x) (W : x<y) (hc : 0<c) :
    (actualFiniteHeightStep x y c hx W hc).H=heightH x y := by
  unfold StepGeometry.H heightH
  rw [actual_finite_height_step_a]
  rfl

theorem actual_all_height_pole_negative (x y c : ℝ) (hx : 0<x) (W : x<y) (hc : 0<c) :
    actualAllHeightPoleRow x y c 0<0 := by
  have V : 0<√referenceCellVolumeSquare := Real.sqrt_pos.2 (by norm_num [referenceCellVolumeSquare])
  have H : 0<heightH x y := actual_finite_height_step_H x y c hx W hc ▸
    (actualFiniteHeightStep x y c hx W hc).H_pos
  unfold actualAllHeightPoleRow
  rw [ite_eq_left (rfl : (0:Fin 3)=0)]
  have E : (-9:ℝ)*c*x*y*heightH x y= -(9*c*x*y*heightH x y) := by ring
  rw [E]
  have hy := hx.trans W
  have hyx := sub_pos.2 W
  have num : 0<(9:ℝ)*c*x*y*heightH x y :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<9) hc) hx) hy) H
  have den : 0<(4:ℝ)*√referenceCellVolumeSquare*(y-x)^3 :=
    mul_pos (mul_pos (by norm_num : (0:ℝ)<4) V) (pow_pos hyx 3)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos num) den

theorem exact_actual_height_schur_to_source (x y c : ℝ) (hx : 0<x) (W : x<y) (hc : 0<c) :
    -(actualAllHeightPoleRow x y c 1*actualAllHeightPoleRow x y c 2)/actualAllHeightPoleRow x y c 0 =
      (actualFiniteHeightStep x y c hx W hc).mixed := by
  let S := actualFiniteHeightStep x y c hx W hc
  have A : √referenceCellVolumeSquare≠0 := (Real.sqrt_pos.2 (by norm_num [referenceCellVolumeSquare])).ne'
  have D : y-x≠0 := (sub_pos.2 W).ne'
  have Y : y≠0 := (hx.trans W).ne'
  have H : heightH x y≠0 := (actual_finite_height_step_H x y c hx W hc ▸ S.H_pos).ne'
  rw [StepGeometry.schur_mixed_formula]
  unfold StepGeometry.mixedClosed
  rw [actual_finite_height_step_L,actual_finite_height_step_H]
  have K : 16*(S.volume)*S.D=16*√referenceCellVolumeSquare*(y-x) := by
    rw [mul_assoc,actual_finite_height_step_volume,mul_assoc]
  rw [K,show (actualFiniteHeightStep x y c hx W hc).charge=c from rfl]
  norm_num [actualAllHeightPoleRow]
  field_simp [A,D,Y,H,hx.ne',hc.ne']
  ring

def actualHeightSchurRead (x y c : ℝ) (a : RegisteredOpenHinge→ℝ) (b : Bool) : ℝ :=
  let R (k : Fin 3) := fderiv ℝ (actualPoleMap c a) (heightRegistration x y) (actualHeightControl b k)
  show ℝ from -(R 1*R 2)/R 0

theorem actual_real_height_schur_interface {x y : ℝ} (hx : 0<x) (W : x<y)
    (B : ExteriorBranchAt (heightRegistration x y)) (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (hc : 0<c) (b : Bool) :
    actualHeightSchurRead x y c a b=(actualFiniteHeightStep x y c hx W hc).mixed := by
  unfold actualHeightSchurRead
  simp only [exact_actual_all_height_pole_rows W B]
  exact exact_actual_height_schur_to_source x y c hx W hc

theorem actual_real_height_interval_from_measured_rows {x y : ℝ} (hx : 0<x) (W : x<y)
    (B : ExteriorBranchAt (heightRegistration x y)) (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (hc : 0<c) (b : Bool) :
    -(1:ℝ)/(x*y*actualHeightSchurRead x y c a b)=
      SAQG.Sixth.CutGluing.rawInterval
        (16*(sourceReferenceStep c hc).volume*(sourceReferenceStep c hc).sqrtA/(9*c))
        heightMetricA (sourceReferenceEquatorRat:ℝ) (sourceReferencePolesRat:ℝ) x y := by
  rw [actual_real_height_schur_interface hx W B c a hc b]
  change (actualFiniteHeightStep x y c hx W hc).tau=_
  rw [source_step_interval_is_raw_interval,actual_finite_height_step_a]
  rfl

#print axioms actual_finite_height_step_volume
#print axioms exact_actual_height_schur_to_source
#print axioms actual_real_height_interval_from_measured_rows
end
end SAQG.Causal.FacetTransport
