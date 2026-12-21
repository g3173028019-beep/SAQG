import Foundation.PolyakovWiegmannBox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Genuine top-left SU(2) rotations in SU(3), with the actual
3-by-3 trace normalization used by the existing WZ functional.
The 1 in the last slot is fixed and carries no current. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

def hopfP : Mat3 := !![1,0,0;0,1,0;0,0,0]
def hopfR : Mat3 := !![0,0,0;0,0,0;0,0,1]
def hopfA : Mat3 := !![Complex.I,0,0;0,-Complex.I,0;0,0,0]
def hopfB : Mat3 := !![0,1,0;-1,0,0;0,0,0]
def hopfC : Mat3 := !![0,Complex.I,0;Complex.I,0,0;0,0,0]

noncomputable def hopfRot (L : Mat3) (t : ℝ) : Mat3 :=
  Real.cos t • hopfP + Real.sin t • L + hopfR

noncomputable def hopfVel (L : Mat3) (t : ℝ) : Mat3 :=
  (-Real.sin t) • hopfP + Real.cos t • L

def IsHopfAxis (L : Mat3) : Prop :=
  L*L = -hopfP ∧ L*hopfP = L ∧ hopfP*L = L ∧ L*hopfR = 0 ∧ hopfR*L = 0

macro "hopf_matrix_calc" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [hopfP,hopfR,hopfA,hopfB,hopfC,Matrix.mul_apply,Matrix.vecMul,dotProduct,
      Fin.sum_univ_three,Matrix.one_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      Complex.I_mul_I]))

theorem hopfA_axis : IsHopfAxis hopfA := by
  unfold IsHopfAxis
  refine ⟨?_,?_,?_,?_,?_⟩ <;> hopf_matrix_calc

theorem hopfB_axis : IsHopfAxis hopfB := by
  unfold IsHopfAxis
  refine ⟨?_,?_,?_,?_,?_⟩ <;> hopf_matrix_calc

theorem hopfCA_comm : comm hopfC hopfA = (2 : ℝ) • hopfB := by
  unfold comm
  hopf_matrix_calc

theorem hopfP_trace : hopfP.trace = 2 := by norm_num [hopfP,Matrix.trace_fin_three]

theorem hopfRotA_explicit (t : ℝ) :
    hopfRot hopfA t =
      !![(Real.cos t:ℂ)+(Real.sin t:ℂ)*Complex.I,0,0;
        0,(Real.cos t:ℂ)-(Real.sin t:ℂ)*Complex.I,0;0,0,1] := by
  unfold hopfRot
  hopf_matrix_calc <;> ring

theorem hopfRotB_explicit (t : ℝ) :
    hopfRot hopfB t = !![(Real.cos t:ℂ),(Real.sin t:ℂ),0;
      -(Real.sin t:ℂ),(Real.cos t:ℂ),0;0,0,1] := by
  unfold hopfRot
  hopf_matrix_calc <;> ring

theorem hopf_circle_sq (t : ℝ) :
    ((Real.cos t:ℂ)^2+(Real.sin t:ℂ)^2)=1 := by
  rw [add_comm]
  exact_mod_cast Real.sin_sq_add_cos_sq t

theorem hopfRotA_specialUnitary (t : ℝ) :
    hopfRot hopfA t ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [hopfRotA_explicit]
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.mul_apply,
        Matrix.vecMul,dotProduct,Fin.sum_univ_three,Matrix.one_apply] <;>
      (try simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.conj_ofReal]) <;>
      (first | (ring_nf; done) | linear_combination (norm := ring_nf) hopf_circle_sq t -
        (Real.sin t:ℂ)^2 * Complex.I_mul_I)
  · norm_num [Matrix.det_fin_three]
    try simp only [← Complex.ofReal_cos,← Complex.ofReal_sin]
    linear_combination (norm := ring_nf) hopf_circle_sq t -
      (Real.sin t:ℂ)^2 * Complex.I_mul_I

theorem hopfRotB_specialUnitary (t : ℝ) :
    hopfRot hopfB t ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [hopfRotB_explicit]
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.mul_apply,
        Matrix.vecMul,dotProduct,Fin.sum_univ_three,Matrix.one_apply] <;>
      (try simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.conj_ofReal]) <;>
      (first | (ring_nf; done) | linear_combination (norm := ring_nf) hopf_circle_sq t)
  · norm_num [Matrix.det_fin_three]
    try simp only [← Complex.ofReal_cos,← Complex.ofReal_sin]
    linear_combination (norm := ring_nf) hopf_circle_sq t

noncomputable def hopfCircle (L : Mat3)
    (hL : ∀ t : ℝ, hopfRot L t ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (f : Space3 →L[ℝ] ℝ) : SmoothSU3 Space3 where
  field x := hopfRot L (f x)
  smooth := by
    unfold hopfRot
    exact (((Real.contDiff_cos.comp f.contDiff).smul contDiff_const).add
      ((Real.contDiff_sin.comp f.contDiff).smul contDiff_const)).add contDiff_const
  unitary_det x := hL (f x)

theorem hopfVel_left_right (L : Mat3) (hL : IsHopfAxis L) (t : ℝ) :
    L*hopfRot L t = hopfVel L t ∧ hopfRot L t*L = hopfVel L t := by
  obtain ⟨hLL,hLP,hPL,hLR,hRL⟩ := hL
  constructor <;> simp [hopfRot,hopfVel,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    hLL,hLP,hPL,hLR,hRL,smul_neg,neg_smul,add_comm]

theorem hopfCircle_dM (L : Mat3)
    (hL : ∀ t : ℝ, hopfRot L t ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (f : Space3 →L[ℝ] ℝ) (x a : Space3) :
    dM (hopfCircle L hL f).field x a = f a • hopfVel L (f x) := by
  have hC := (Real.hasDerivAt_cos (f x)).comp_hasFDerivAt x f.hasFDerivAt
  have hS := (Real.hasDerivAt_sin (f x)).comp_hasFDerivAt x f.hasFDerivAt
  have h := ((hC.smul_const hopfP).add (hS.smul_const L)).add_const hopfR
  have hF : HasFDerivAt (hopfCircle L hL f).field
      ((-Real.sin (f x) • f).smulRight hopfP + (Real.cos (f x) • f).smulRight L) x := h
  rw [dM,hF.fderiv]
  change ((-Real.sin (f x))*f a) • hopfP+(Real.cos (f x)*f a) • L = _
  simp only [hopfVel,smul_add,smul_smul,mul_comm (f a)]

theorem hopfCircle_current (L : Mat3) (hAx : IsHopfAxis L)
    (hL : ∀ t : ℝ, hopfRot L t ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (f : Space3 →L[ℝ] ℝ) (x a : Space3) :
    current (hopfCircle L hL f) x a = f a • L := by
  rw [current,hopfCircle_dM,mul_smul_comm,← (hopfVel_left_right L hAx (f x)).2]
  change f a • (invField (hopfCircle L hL f) x * ((hopfCircle L hL f).field x * L)) = _
  rw [← mul_assoc,invField_left,one_mul]

theorem hopfCircle_rightCurrent (L : Mat3) (hAx : IsHopfAxis L)
    (hL : ∀ t : ℝ, hopfRot L t ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (f : Space3 →L[ℝ] ℝ) (x a : Space3) :
    gaugeRightCurrent (hopfCircle L hL f) x a = f a • L := by
  rw [gaugeRightCurrent,hopfCircle_dM,smul_mul_assoc,← (hopfVel_left_right L hAx (f x)).1]
  change f a • ((L*(hopfCircle L hL f).field x)*invField (hopfCircle L hL f) x) = _
  rw [mul_assoc,invField_right,mul_one]

theorem hopfRotB_conjugate_A (t : ℝ) :
    star (hopfRot hopfB t)*hopfA*hopfRot hopfB t =
      (Real.cos t^2-Real.sin t^2) • hopfA+(2*Real.sin t*Real.cos t) • hopfC := by
  rw [hopfRotB_explicit]
  hopf_matrix_calc <;> push_cast <;>
    (try simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.conj_ofReal]) <;> ring

end SAQG.Foundation.WessZumino
