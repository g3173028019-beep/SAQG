import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Original §26 lines 7386–7449. Actual trace reversal of the supported
four-dimensional metric law in the orthonormal material/screen frame,
then independent inversion of the one-family determinant. -/
open Matrix
open scoped Matrix
noncomputable section
namespace SAQG.Gravity.AreaCarrier
set_option maxHeartbeats 1800000

abbrev Cov4 := Matrix (Fin 4) (Fin 4) ℝ

def axialMetric : Cov4 := diagonal (![(-1:ℝ),1,1,1])

def axialTrace (A : Cov4) : ℝ := -A 0 0+A 1 1+A 2 2+A 3 3

def traceReversed (T : Cov4) : Cov4 := T-(axialTrace T/2) • axialMetric

def einsteinTensor (Ric : Cov4) : Cov4 := traceReversed Ric

def sourceMetricLaw (F : ℝ) (Ric T other : Cov4) : Prop :=
  (2*F) • einsteinTensor Ric=T+other

def axialStressCov (ρ J p : ℝ) : Cov4 :=
  !![ρ, -J, 0, 0; -J, p, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

def reducedRicci (F : ℝ) (Ric other : Cov4) : Cov4 :=
  Ric-(2*F)⁻¹ • traceReversed other

theorem axial_traceReversal_involutive (T : Cov4) : traceReversed (traceReversed T)=T := by
  have ht : axialTrace (traceReversed T)= -axialTrace T := by
    simp [axialTrace,traceReversed,axialMetric,Matrix.smul_apply,Matrix.sub_apply]
    ring
  unfold traceReversed
  rw [show axialTrace (T - (axialTrace T / 2) • axialMetric)= -axialTrace T from ht]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem axialTrace_add (A B : Cov4) : axialTrace (A+B)=axialTrace A+axialTrace B := by
  simp only [axialTrace,Matrix.add_apply]
  ring
private theorem axialTrace_smul (a : ℝ) (A : Cov4) : axialTrace (a • A)=a*axialTrace A := by
  simp only [axialTrace,Matrix.smul_apply,smul_eq_mul]
  ring
private theorem traceReversed_add (A B : Cov4) : traceReversed (A+B)=traceReversed A+traceReversed B := by
  unfold traceReversed
  rw [axialTrace_add]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring
private theorem traceReversed_smul (a : ℝ) (A : Cov4) :
    traceReversed (a • A)=a • traceReversed A := by
  unfold traceReversed
  rw [axialTrace_smul]
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  ring

theorem actual_metric_law_reduced_ricci (F : ℝ) (hF : F≠0)
    (Ric T other : Cov4) (h : sourceMetricLaw F Ric T other) :
    reducedRicci F Ric other=(2*F)⁻¹ • traceReversed T := by
  have h0 : (2*F) • Ric=traceReversed T+traceReversed other := by
    have hr := congrArg traceReversed h
    simpa only [sourceMetricLaw,einsteinTensor,traceReversed_smul,traceReversed_add,
      axial_traceReversal_involutive] using hr
  have hi : (2*F)≠0 := mul_ne_zero (by norm_num) hF
  have hr := congrArg (fun A : Cov4 => (2*F)⁻¹ • A) h0
  rw [smul_smul,inv_mul_cancel₀ hi,one_smul,smul_add] at hr
  rw [reducedRicci,hr,add_sub_cancel_right]

def screenRicciRead (R : Cov4) : ℝ := (R 2 2+R 3 3)/2

def nullPlusRead (R : Cov4) : ℝ := (R 0 0+R 0 1+R 1 0+R 1 1)/2
def nullMinusRead (R : Cov4) : ℝ := (R 0 0-R 0 1-R 1 0+R 1 1)/2
def nullMixedRead (R : Cov4) : ℝ := (R 0 0-R 0 1+R 1 0-R 1 1)/2

def nullFrameVector (sign : ℝ) : Fin 4→ℝ :=
  ![1/Real.sqrt 2,sign/Real.sqrt 2,0,0]

def quadFramePair (A : Cov4) (v w : Fin 4→ℝ) : ℝ := ∑ i,∑ j, v i*A i j*w j

private theorem normalized_frame_pair (R : Cov4) (s t : ℝ) :
    quadFramePair R (nullFrameVector s) (nullFrameVector t) =
      (R 0 0+t*R 0 1+s*R 1 0+s*t*R 1 1)/2 := by
  have h : Real.sqrt (2:ℝ)^2=2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt (2:ℝ)≠0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  norm_num [quadFramePair,nullFrameVector,Fin.sum_univ_four]
  field_simp [hn]
  nlinarith only [congrArg (fun A : ℝ =>
    A*(R 0 0+t*R 0 1+s*R 1 0+s*t*R 1 1)) h]

theorem true_null_readings_normalization (R : Cov4) :
    quadFramePair axialMetric (nullFrameVector 1) (nullFrameVector (-1)) = -1 ∧
    quadFramePair R (nullFrameVector 1) (nullFrameVector 1)=nullPlusRead R ∧
    quadFramePair R (nullFrameVector (-1)) (nullFrameVector (-1))=nullMinusRead R ∧
    quadFramePair R (nullFrameVector 1) (nullFrameVector (-1))=nullMixedRead R := by
  simp only [normalized_frame_pair]
  norm_num [axialMetric,Matrix.diagonal_apply,nullPlusRead,nullMinusRead,nullMixedRead]
  ring_nf
  trivial

theorem reduced_same_body_frame_exact (F : ℝ) (hF : F≠0) (Ric other : Cov4)
    (ρ J p : ℝ) (h : sourceMetricLaw F Ric (axialStressCov ρ J p) other) :
    let R := reducedRicci F Ric other
    R = !![(ρ+p)/(4*F), -J/(2*F), 0, 0;
       -J/(2*F), (ρ+p)/(4*F), 0, 0;
       0, 0, (ρ-p)/(4*F), 0;
       0, 0, 0, (ρ-p)/(4*F)] := by
  intro R
  rw [show R=(2*F)⁻¹ • traceReversed (axialStressCov ρ J p) from
    actual_metric_law_reduced_ricci F hF Ric _ other h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [traceReversed,axialTrace,axialMetric,axialStressCov,Matrix.diagonal_apply,Matrix.smul_apply,
      Matrix.sub_apply] <;>
    field_simp [hF] <;> ring

theorem actual_ribbon_curvature_readings (F : ℝ) (hF : F≠0) (Ric other : Cov4)
    (ρ J p : ℝ) (h : sourceMetricLaw F Ric (axialStressCov ρ J p) other) :
    let R := reducedRicci F Ric other
    screenRicciRead R=(ρ-p)/(4*F) ∧
    nullPlusRead R=(ρ+p-2*J)/(4*F) ∧
    nullMinusRead R=(ρ+p+2*J)/(4*F) ∧
    nullMixedRead R=0 := by
  intro R
  have he := reduced_same_body_frame_exact F hF Ric other ρ J p h
  change R=_ at he
  rw [he]
  norm_num [screenRicciRead,nullPlusRead,nullMinusRead,nullMixedRead]
  grind

def physicalRibbonDensity (τ c : ℝ) : ℝ := τ/c
def physicalRibbonCurrent (τ b c : ℝ) : ℝ := (τ/c)*b
def physicalRibbonPressure (τ b c : ℝ) : ℝ := (τ/c)*(b^2-c^2)

theorem actual_ribbon_stress_determinant (τ b c : ℝ) (hc : c≠0) :
    physicalRibbonCurrent τ b c ^2-physicalRibbonDensity τ c*physicalRibbonPressure τ b c=τ^2 := by
  unfold physicalRibbonCurrent physicalRibbonDensity physicalRibbonPressure
  field_simp
  ring

theorem actual_curvature_determinant_elimination (F ρ J p K Lplus Lminus : ℝ) (hF : F≠0)
    (hK : K=(ρ-p)/(4*F)) (hp : Lplus=(ρ+p-2*J)/(4*F))
    (hm : Lminus=(ρ+p+2*J)/(4*F)) :
    (2*F)^2*(K^2-Lplus*Lminus)=J^2-ρ*p := by
  rw [hK,hp,hm]
  field_simp
  ring

theorem original_area_carrier_absolute_strength (F τ b c : ℝ) (hF : 0<F) (hτ : 0<τ)
    (hc : 0<c) (Ric other : Cov4)
    (h : sourceMetricLaw F Ric
      (axialStressCov (physicalRibbonDensity τ c) (physicalRibbonCurrent τ b c)
        (physicalRibbonPressure τ b c)) other) :
    let R := reducedRicci F Ric other
    let D := (screenRicciRead R)^2-nullPlusRead R*nullMinusRead R
    0<D ∧ (2*F)^2*D=τ^2 ∧ F=τ/(2*Real.sqrt D) := by
  intro R D
  obtain ⟨hK,hp,hm,_⟩ := actual_ribbon_curvature_readings F hF.ne' Ric other _ _ _ h
  have hEq : (2*F)^2*D=τ^2 := by
    rw [show (2*F)^2*D=physicalRibbonCurrent τ b c ^2-
        physicalRibbonDensity τ c*physicalRibbonPressure τ b c from
      actual_curvature_determinant_elimination F _ _ _ _ _ _ hF.ne' hK hp hm]
    exact actual_ribbon_stress_determinant τ b c hc.ne'
  have hd : 0<D := by
    have ht : 0<(2*F)^2*D := hEq.symm ▸ sq_pos_of_pos hτ
    exact pos_of_mul_pos_right ht (sq_nonneg _)
  have hh : (2*F*Real.sqrt D)^2=τ^2 := by
    rw [mul_pow,Real.sq_sqrt hd.le,hEq]
  have hp0 : 0<2*F*Real.sqrt D := by positivity
  have hL : 2*F*Real.sqrt D=τ := by
    have hh' := (sq_eq_sq_iff_abs_eq_abs _ _).mp hh
    simpa only [abs_of_pos hp0,abs_of_pos hτ] using hh'
  refine ⟨hd,hEq,?_⟩
  apply (eq_div_iff (show 2*Real.sqrt D≠0 by positivity)).mpr
  linarith only [show F*(2*Real.sqrt D)=2*F*Real.sqrt D by ring,hL]

theorem original_quiet_area_carrier_curvature (F τ : ℝ) (hF : 0<F) (Ric other : Cov4)
    (h : sourceMetricLaw F Ric (axialStressCov τ 0 (-τ)) other) :
    (2*F)*screenRicciRead (reducedRicci F Ric other)=τ ∧
      nullPlusRead (reducedRicci F Ric other)=0 ∧ nullMinusRead (reducedRicci F Ric other)=0 := by
  obtain ⟨hK,hp,hm,_⟩ := actual_ribbon_curvature_readings F hF.ne' Ric other _ _ _ h
  refine ⟨?_ , ?_, ?_⟩
  · rw [hK]
    field_simp
    ring
  · rw [hp]; ring
  · rw [hm]; ring

theorem axial_boost_preserves_stress_det (ρ J p A B : ℝ) (h : A^2-B^2=1) :
    let ρ' := A^2*ρ-2*A*B*J+B^2*p
    let J' := (A^2+B^2)*J-A*B*(ρ+p)
    let p' := B^2*ρ-2*A*B*J+A^2*p
    J'^2-ρ'*p'=J^2-ρ*p := by
  intro ρ' J' p'
  have he : J'^2-ρ'*p'=(A^2-B^2)^2*(J^2-ρ*p) := by
    unfold ρ' J' p'
    ring
  rw [he,h]
  ring

theorem axial_null_boost_product (R : Cov4) (κ : ℝ) (hκ : κ≠0) :
    quadFramePair R (κ • nullFrameVector 1) (κ • nullFrameVector 1)*
      quadFramePair R (κ⁻¹ • nullFrameVector (-1)) (κ⁻¹ • nullFrameVector (-1))=
      nullPlusRead R*nullMinusRead R := by
  have hScale (a : ℝ) (v : Fin 4→ℝ) :
      quadFramePair R (a • v) (a • v)=a^2*quadFramePair R v v := by
    simp only [quadFramePair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨_,hP,hM,_⟩ := true_null_readings_normalization R
  rw [hScale,hScale,hP,hM]
  field_simp

theorem one_null_front_extinguishes_corresponding_reading (F r b c : ℝ) (hF : F≠0)
    (hc : 0<c) (h₁ : -1≤b-c) (h₂ : b+c≤1) (Ric other : Cov4)
    (h : sourceMetricLaw F Ric (axialStressCov r (r*b) (r*(b^2-c^2))) other) :
    let R := reducedRicci F Ric other
    ((b+c)^2=1 → nullPlusRead R=0) ∧ ((b-c)^2=1 → nullMinusRead R=0) := by
  intro R
  obtain ⟨_,hp,hm,_⟩ := actual_ribbon_curvature_readings F hF Ric other _ _ _ h
  constructor
  · intro hh
    have hb : b+c=1 := by
      have hs : (b+c)^2=(1:ℝ)^2 := by rw [hh]; norm_num
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with k|k
      · exact k
      · linarith
    have hh0 : r+r*(b^2-c^2)-2*(r*b)=0 := by
      rw [show b=1-c by linarith]
      ring
    exact hp.trans (by rw [hh0,zero_div])
  · intro hh
    have hb : b-c= -1 := by
      have hs : (b-c)^2=(1:ℝ)^2 := by rw [hh]; norm_num
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with k|k
      · linarith
      · exact k
    have hh0 : r+r*(b^2-c^2)+2*(r*b)=0 := by
      rw [show b=c-1 by linarith]
      ring
    exact hm.trans (by rw [hh0,zero_div])

#print axioms axial_traceReversal_involutive
#print axioms actual_metric_law_reduced_ricci
#print axioms true_null_readings_normalization
#print axioms reduced_same_body_frame_exact
#print axioms actual_ribbon_curvature_readings
#print axioms actual_ribbon_stress_determinant
#print axioms actual_curvature_determinant_elimination
#print axioms original_area_carrier_absolute_strength
#print axioms original_quiet_area_carrier_curvature
#print axioms axial_boost_preserves_stress_det
#print axioms axial_null_boost_product
#print axioms one_null_front_extinguishes_corresponding_reading
end SAQG.Gravity.AreaCarrier
