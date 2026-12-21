import Foundation.WessZuminoSU3Avoidance
import Foundation.WessZuminoBox

/-! An exact cubical parameterization of the genuine standard
3-simplex, with each of its four genuine faces and the two collapsed
cube faces explicit. This is geometric data for reusing the checked
rectangular WZ Stokes without a nonexistent general simplex integral
API. It does not yet identify all smooth singular chain periods. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

abbrev Duffy2 := Fin 2 → ℝ

def wzDuffy2 (x : Duffy2) : Real3 :=
  ![x 0,(1-x 0)*x 1,(1-x 0)*(1-x 1)]

def wzDuffy3 (x : Real3) : Real4 :=
  ![x 0,(1-x 0)*x 1,(1-x 0)*(1-x 1)*x 2,(1-x 0)*(1-x 1)*(1-x 2)]

theorem wzDuffy3_maps_simplex (x : Real3) (hx : x ∈ Icc 0 1) :
    wzDuffy3 x ∈ su3Simplex3Weights := by
  rw [su3Simplex3Weights,Convexity.StdSimplex.range_toFun_comp_weights]
  have h (i : Fin 3) : 0 ≤ x i ∧ 0 ≤ 1-x i :=
    ⟨hx.1 i,sub_nonneg.mpr (hx.2 i)⟩
  constructor
  · apply Set.mem_iInter.2
    intro i
    change 0 ≤ wzDuffy3 x i
    fin_cases i
    · exact (h 0).1
    · exact mul_nonneg (h 0).2 (h 1).1
    · exact mul_nonneg (mul_nonneg (h 0).2 (h 1).2) (h 2).1
    · exact mul_nonneg (mul_nonneg (h 0).2 (h 1).2) (h 2).2
  · change (∑ i : Fin 4, wzDuffy3 x i) = 1
    rw [Fin.sum_univ_four]
    simp [wzDuffy3] <;> ring

private theorem wzInsert_3_0 (b : ℝ) (x : Fin 2 → ℝ) :
    Fin.insertNth (0 : Fin 3) b x = ![b,x 0,x 1] := by
  funext j
  fin_cases j
  · exact Fin.insertNth_apply_same (α := fun _ : Fin 3 => ℝ) 0 b x
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => ℝ) 0 b x 0
    rw [show (0:Fin 3).succAbove (0:Fin 2) = 1 by decide] at h
    exact h
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => ℝ) 0 b x 1
    rw [show (0:Fin 3).succAbove (1:Fin 2) = 2 by decide] at h
    exact h

private theorem wzInsert_3_1 (b : ℝ) (x : Fin 2 → ℝ) :
    Fin.insertNth (1 : Fin 3) b x = ![x 0,b,x 1] := by
  funext j
  fin_cases j
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => ℝ) 1 b x 0
    rw [show (1:Fin 3).succAbove (0:Fin 2) = 0 by decide] at h
    exact h
  · exact Fin.insertNth_apply_same (α := fun _ : Fin 3 => ℝ) 1 b x
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => ℝ) 1 b x 1
    rw [show (1:Fin 3).succAbove (1:Fin 2) = 2 by decide] at h
    exact h

private theorem wzInsert_3_2 (b : ℝ) (x : Fin 2 → ℝ) :
    Fin.insertNth (2 : Fin 3) b x = ![x 0,x 1,b] := by
  funext j
  fin_cases j
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => ℝ) 2 b x 0
    rw [show (2:Fin 3).succAbove (0:Fin 2) = 0 by decide] at h
    exact h
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => ℝ) 2 b x 1
    rw [show (2:Fin 3).succAbove (1:Fin 2) = 1 by decide] at h
    exact h
  · exact Fin.insertNth_apply_same (α := fun _ : Fin 3 => ℝ) 2 b x

private theorem wzInsert_4_0 (b : ℝ) (x : Fin 3 → ℝ) :
    Fin.insertNth (0 : Fin 4) b x = ![b,x 0,x 1,x 2] := by
  funext j
  fin_cases j
  · exact Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℝ) 0 b x
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 0 b x 0
    rw [show (0:Fin 4).succAbove (0:Fin 3) = 1 by decide] at h
    exact h
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 0 b x 1
    rw [show (0:Fin 4).succAbove (1:Fin 3) = 2 by decide] at h
    exact h
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 0 b x 2
    rw [show (0:Fin 4).succAbove (2:Fin 3) = 3 by decide] at h
    exact h

private theorem wzInsert_4_1 (b : ℝ) (x : Fin 3 → ℝ) :
    Fin.insertNth (1 : Fin 4) b x = ![x 0,b,x 1,x 2] := by
  funext j
  fin_cases j
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 1 b x 0
    rw [show (1:Fin 4).succAbove (0:Fin 3) = 0 by decide] at h
    exact h
  · exact Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℝ) 1 b x
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 1 b x 1
    rw [show (1:Fin 4).succAbove (1:Fin 3) = 2 by decide] at h
    exact h
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 1 b x 2
    rw [show (1:Fin 4).succAbove (2:Fin 3) = 3 by decide] at h
    exact h

private theorem wzInsert_4_2 (b : ℝ) (x : Fin 3 → ℝ) :
    Fin.insertNth (2 : Fin 4) b x = ![x 0,x 1,b,x 2] := by
  funext j
  fin_cases j
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 2 b x 0
    rw [show (2:Fin 4).succAbove (0:Fin 3) = 0 by decide] at h
    exact h
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 2 b x 1
    rw [show (2:Fin 4).succAbove (1:Fin 3) = 1 by decide] at h
    exact h
  · exact Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℝ) 2 b x
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 2 b x 2
    rw [show (2:Fin 4).succAbove (2:Fin 3) = 3 by decide] at h
    exact h

private theorem wzInsert_4_3 (b : ℝ) (x : Fin 3 → ℝ) :
    Fin.insertNth (3 : Fin 4) b x = ![x 0,x 1,x 2,b] := by
  funext j
  fin_cases j
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 3 b x 0
    rw [show (3:Fin 4).succAbove (0:Fin 3) = 0 by decide] at h
    exact h
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 3 b x 1
    rw [show (3:Fin 4).succAbove (1:Fin 3) = 1 by decide] at h
    exact h
  · have h := Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℝ) 3 b x 2
    rw [show (3:Fin 4).succAbove (2:Fin 3) = 2 by decide] at h
    exact h
  · exact Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℝ) 3 b x

theorem wzDuffy3_lower0 (x : Duffy2) :
    wzDuffy3 (Fin.insertNth 0 0 x) = Fin.insertNth 0 0 (wzDuffy2 x) := by
  rw [wzInsert_3_0, wzInsert_4_0]
  funext i
  fin_cases i <;> simp [wzDuffy3,wzDuffy2]

theorem wzDuffy3_lower1 (x : Duffy2) :
    wzDuffy3 (Fin.insertNth 1 0 x) = Fin.insertNth 1 0 (wzDuffy2 x) := by
  rw [wzInsert_3_1, wzInsert_4_1]
  funext i
  fin_cases i <;> simp [wzDuffy3,wzDuffy2]

theorem wzDuffy3_lower2 (x : Duffy2) :
    wzDuffy3 (Fin.insertNth 2 0 x) = Fin.insertNth 2 0 (wzDuffy2 x) := by
  rw [wzInsert_3_2, wzInsert_4_2]
  funext i
  fin_cases i <;> simp [wzDuffy3,wzDuffy2]

theorem wzDuffy3_upper2 (x : Duffy2) :
    wzDuffy3 (Fin.insertNth 2 1 x) = Fin.insertNth 3 0 (wzDuffy2 x) := by
  rw [wzInsert_3_2, wzInsert_4_3]
  funext i
  fin_cases i <;> simp [wzDuffy3,wzDuffy2]

theorem wzDuffy3_upper0_collapsed (x : Duffy2) :
    wzDuffy3 (Fin.insertNth 0 1 x) = ![1,0,0,0] := by
  rw [wzInsert_3_0]
  funext i
  fin_cases i <;> simp [wzDuffy3]

theorem wzDuffy3_upper1_collapsed (x : Duffy2) :
    wzDuffy3 (Fin.insertNth 1 1 x) = ![x 0,1-x 0,0,0] := by
  rw [wzInsert_3_1]
  funext i
  fin_cases i <;> simp [wzDuffy3]

/-- Restricting any actual face data after the Duffy map is precisely
composition with the inherited 2-simplex parameterization. -/
theorem wzDuffy3_face_pullback {X : Type*} (F : Real4 → X) (x : Duffy2) :
    F (wzDuffy3 (Fin.insertNth 0 0 x)) = F (Fin.insertNth 0 0 (wzDuffy2 x)) ∧
    F (wzDuffy3 (Fin.insertNth 1 0 x)) = F (Fin.insertNth 1 0 (wzDuffy2 x)) ∧
    F (wzDuffy3 (Fin.insertNth 2 0 x)) = F (Fin.insertNth 2 0 (wzDuffy2 x)) ∧
    F (wzDuffy3 (Fin.insertNth 2 1 x)) = F (Fin.insertNth 3 0 (wzDuffy2 x)) :=
  ⟨congrArg F (wzDuffy3_lower0 x),congrArg F (wzDuffy3_lower1 x),
    congrArg F (wzDuffy3_lower2 x),congrArg F (wzDuffy3_upper2 x)⟩

end SAQG.Foundation.WessZumino
