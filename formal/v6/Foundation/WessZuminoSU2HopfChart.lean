import Foundation.WessZuminoSU2Period
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The explicit Hopf period chart covers the actual embedded unit
SU(2) sphere of blocks, and is one-to-one on the open positive-radius
and positive-phase chart. Boundary identifications are not asserted
to establish homology primitivity or all SU(3) periods. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ComplexConjugate
namespace SAQG.Foundation.WessZumino

def embeddedSU2Block (z w : ℂ) : Mat3 :=
  !![z,w,0;-conj w,conj z,0;0,0,1]

theorem hopfZ_phase_form (f : Space3 →L[ℝ] ℝ) (x : Space3) :
    (hopfZ f).field x =
      !![circleMap 0 1 (f x),0,0;0,circleMap 0 1 (-f x),0;0,0,1] := by
  change hopfRot hopfA (f x) = _
  rw [hopfRotA_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [circleMap_zero,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,sub_eq_add_neg]
  rw [← neg_mul (f x : ℂ) Complex.I, ← Complex.ofReal_neg (f x), Complex.exp_mul_I,
    ← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,neg_mul]

theorem hopfY_phase_form (x : Space3) :
    hopfY.field x = !![circleMap 0 (Real.cos (x 0)) 0,circleMap 0 (Real.sin (x 0)) 0,0;
      -circleMap 0 (Real.sin (x 0)) 0,circleMap 0 (Real.cos (x 0)) 0,0;0,0,1] := by
  change hopfRot hopfB (x 0) = _
  rw [hopfRotB_explicit]
  simp [circleMap_zero]

theorem hopfSU2_phase_form (x : Space3) : hopfSU2.field x =
    embeddedSU2Block (circleMap 0 (Real.cos (x 0)) (x 1))
      (circleMap 0 (Real.sin (x 0)) (x 2)) := by
  change (hopfZ hopfL).field x * hopfY.field x * (hopfZ hopfS).field x = _
  rw [hopfZ_phase_form hopfL,hopfY_phase_form,hopfZ_phase_form hopfS]
  have hplus : hopfL x + hopfS x = x 1 := by
    simp [hopfL,hopfS,hopfCoord]
    ring
  have hminus : hopfL x + -hopfS x = x 2 := by
    simp [hopfL,hopfS,hopfCoord]
    ring
  have hnplus : -hopfL x + -hopfS x = -x 1 := by linarith
  have hnminus : -hopfL x + hopfS x = -x 2 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [embeddedSU2Block,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three,
      circleMap_zero_mul,conj_circleMap_zero,hplus,hminus,hnplus,hnminus]

def hopfClosedBox : Set Space3 := {x |
  x 0 ∈ Icc 0 (Real.pi/2) ∧ x 1 ∈ Icc 0 (2*Real.pi) ∧ x 2 ∈ Icc 0 (2*Real.pi)}

def hopfOpenBox : Set Space3 := {x |
  x 0 ∈ Ioo 0 (Real.pi/2) ∧ x 1 ∈ Ioo 0 (2*Real.pi) ∧ x 2 ∈ Ioo 0 (2*Real.pi)}

theorem complex_has_phase_in_full_turn (z : ℂ) :
    ∃ p ∈ Icc 0 (2*Real.pi), circleMap 0 ‖z‖ p = z := by
  have hπ := Real.pi_pos
  by_cases hp : 0 ≤ z.arg
  · exact ⟨z.arg,⟨hp,by linarith [Complex.arg_le_pi z]⟩,circleMap_zero_norm_arg z⟩
  · refine ⟨z.arg+2*Real.pi,⟨?_,by linarith⟩,?_⟩
    · linarith [Complex.neg_pi_lt_arg z]
    · rw [periodic_circleMap, circleMap_zero_norm_arg]

theorem hopfSU2_hits_unit_block (z w : ℂ) (hunit : ‖z‖^2+‖w‖^2=1) :
    ∃ x ∈ hopfClosedBox, hopfSU2.field x = embeddedSU2Block z w := by
  obtain ⟨p,hp,hzp⟩ := complex_has_phase_in_full_turn z
  obtain ⟨q,hq,hwq⟩ := complex_has_phase_in_full_turn w
  let θ := Real.arccos ‖z‖
  have hθ : θ ∈ Icc 0 (Real.pi/2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (norm_nonneg _)⟩
  have hz_le : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z,sq_nonneg (‖z‖-1),sq_nonneg ‖w‖]
  have hc : Real.cos θ = ‖z‖ := Real.cos_arccos (by linarith [norm_nonneg z]) hz_le
  have hs : Real.sin θ = ‖w‖ := by
    unfold θ
    rw [Real.sin_arccos,show 1-‖z‖^2 = ‖w‖^2 by linarith,Real.sqrt_sq (norm_nonneg w)]
  refine ⟨![θ,p,q],⟨hθ,hp,hq⟩,?_⟩
  rw [hopfSU2_phase_form]
  change embeddedSU2Block (circleMap 0 (Real.cos θ) p) (circleMap 0 (Real.sin θ) q) = _
  rw [hc,hs,hzp,hwq]

theorem hopfSU2_unique_on_openBox : Set.InjOn hopfSU2.field hopfOpenBox := by
  intro x hx y hy he
  change x 0 ∈ Ioo 0 (Real.pi/2) ∧ x 1 ∈ Ioo 0 (2*Real.pi) ∧ x 2 ∈ Ioo 0 (2*Real.pi) at hx
  change y 0 ∈ Ioo 0 (Real.pi/2) ∧ y 1 ∈ Ioo 0 (2*Real.pi) ∧ y 2 ∈ Ioo 0 (2*Real.pi) at hy
  have hπ := Real.pi_pos
  have hz := congrArg (fun U : Mat3 => U 0 0) he
  have hw := congrArg (fun U : Mat3 => U 0 1) he
  rw [hopfSU2_phase_form,hopfSU2_phase_form] at hz hw
  change circleMap 0 (Real.cos (x 0)) (x 1) = circleMap 0 (Real.cos (y 0)) (y 1) at hz
  change circleMap 0 (Real.sin (x 0)) (x 2) = circleMap 0 (Real.sin (y 0)) (y 2) at hw
  have hcx := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1.1],hx.1.2⟩
  have hcy := Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1.1],hy.1.2⟩
  have hcos := congrArg norm hz
  rw [norm_circleMap_zero,norm_circleMap_zero,abs_of_pos hcx,abs_of_pos hcy] at hcos
  have h0 : x 0 = y 0 := Real.strictAntiOn_cos.injOn
    ⟨hx.1.1.le,by linarith [hx.1.2]⟩ ⟨hy.1.1.le,by linarith [hy.1.2]⟩ hcos
  rw [← h0] at hz hw
  have h1 : x 1 = y 1 := eq_of_circleMap_eq hcx.ne' (abs_lt.2
    ⟨by linarith [hx.2.1.1,hy.2.1.2],by linarith [hx.2.1.2,hy.2.1.1]⟩) hz
  have hsx : 0 < Real.sin (x 0) := Real.sin_pos_of_pos_of_lt_pi hx.1.1 (by linarith [hx.1.2])
  have h2 : x 2 = y 2 := eq_of_circleMap_eq hsx.ne' (abs_lt.2
    ⟨by linarith [hx.2.2.1,hy.2.2.2],by linarith [hx.2.2.2,hy.2.2.1]⟩) hw
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem embeddedUnitSU2_specialUnitary (z w : ℂ) (hunit : ‖z‖^2+‖w‖^2=1) :
    embeddedSU2Block z w ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  obtain ⟨x,_,hx⟩ := hopfSU2_hits_unit_block z w hunit
  rw [← hx]
  exact hopfSU2.unitary_det x

noncomputable def hopfSphereFrame (θ φ ψ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos θ*Real.cos φ,-Real.sin θ*Real.cos φ,-Real.cos θ*Real.sin φ,0;
     Real.cos θ*Real.sin φ,-Real.sin θ*Real.sin φ,Real.cos θ*Real.cos φ,0;
     Real.sin θ*Real.cos ψ,Real.cos θ*Real.cos ψ,0,-Real.sin θ*Real.sin ψ;
     Real.sin θ*Real.sin ψ,Real.cos θ*Real.sin ψ,0,Real.sin θ*Real.cos ψ]

/-- In the ordered real coordinates (Re z,Im z,Re w,Im w), the
columns are the outward radius followed by the ordered Hopf
tangents. Thus the positive trace-period Hopf convention is the
reverse of the standard ambient outward orientation. -/
theorem hopfSphereFrame_det (θ φ ψ : ℝ) :
    (hopfSphereFrame θ φ ψ).det = -(Real.cos θ * Real.sin θ) := by
  have he : (hopfSphereFrame θ φ ψ).det = -(Real.cos θ*Real.sin θ) *
      (Real.sin θ^2+Real.cos θ^2) * (Real.sin φ^2+Real.cos φ^2) * (Real.sin ψ^2+Real.cos ψ^2) := by
    unfold hopfSphereFrame
    rw [Matrix.det_succ_row_zero]
    norm_num [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove, -Real.sin_sq_add_cos_sq]
    ring
  rw [he,Real.sin_sq_add_cos_sq,Real.sin_sq_add_cos_sq,Real.sin_sq_add_cos_sq]
  ring

theorem hopfSU2_cubeDensity_of_outwardFrame (θ φ ψ : ℝ) :
    (cubeDensity hopfSU2 (spaceBasis 0) (spaceBasis 1) (spaceBasis 2) ![θ,φ,ψ]).re =
      -12 * (hopfSphereFrame θ φ ψ).det := by
  rw [hopfSU2_cubeDensity,hopfSphereFrame_det]
  change 12*Real.sin θ*Real.cos θ = _
  ring

/-- Trivial phase on this particular embedded cycle detects exactly
integer level in the chosen normalization. Necessity here is not
sufficiency on arbitrary SU(3) cycles. -/
theorem hopfSU2_single_period_phase_iff (k : ℝ) :
    Complex.exp ((k:ℂ) *
      ((hopfPeriod hopfSU2 (spaceBasis 0) (spaceBasis 1) (spaceBasis 2)/(12*Real.pi):ℝ):ℂ) *
      Complex.I) = 1 ↔ ∃ n : ℤ, k = n := by
  rw [hopfSU2_standardWZ_normalization, Complex.exp_eq_one_iff]
  push_cast
  have hnz : 2*(Real.pi:ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,Complex.ofReal_injective ?_⟩
    push_cast
    apply mul_right_cancel₀ hnz
    simpa only [mul_assoc] using hn
  · rintro ⟨n,rfl⟩
    refine ⟨n,?_⟩
    push_cast
    ring

end SAQG.Foundation.WessZumino
