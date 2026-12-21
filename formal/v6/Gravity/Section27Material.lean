import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! RECOVERY DRAFT. Reconstructed source-local material action derivative,
its force-free axial null direction, and the measured deficit calibration.
The lost source's exact bytes and a fresh Lean check are not asserted. -/
noncomputable section
set_option autoImplicit false
namespace SAQG.Full.Gravity.ProductScreen

/-- Axial volume with the actual determinant of a symmetric 2×2 metric. -/
def axialWork (T a b c : ℝ) : ℝ := -T*Real.sqrt (b*b-a*c)

theorem actual_axial_material_first_variation
    (T a b c da db dc : ℝ) (h : 0<b*b-a*c) :
    HasDerivAt (fun s=>axialWork T (a+s*da) (b+s*db) (c+s*dc))
      (-T*((2*b*db-da*c-a*dc)/(2*Real.sqrt (b*b-a*c)))) 0 := by
  have ha : HasDerivAt (fun s : ℝ=>a+s*da) da 0 := by
    simpa only [one_mul,id_eq] using HasDerivAt.const_add a ((hasDerivAt_id (0:ℝ)).mul_const da)
  have hb : HasDerivAt (fun s : ℝ=>b+s*db) db 0 := by
    simpa only [one_mul,id_eq] using HasDerivAt.const_add b ((hasDerivAt_id (0:ℝ)).mul_const db)
  have hc : HasDerivAt (fun s : ℝ=>c+s*dc) dc 0 := by
    simpa only [one_mul,id_eq] using HasDerivAt.const_add c ((hasDerivAt_id (0:ℝ)).mul_const dc)
  have hdet := HasDerivAt.fun_sub (HasDerivAt.fun_mul hb hb) (HasDerivAt.fun_mul ha hc)
  have h0 : (b+(0:ℝ)*db)*(b+0*db)-(a+0*da)*(c+0*dc)≠0 := by simpa using h.ne'
  have hd := (hdet.sqrt h0).const_mul (-T)
  convert hd using 1
  · funext s; rfl
  · simp only [zero_mul,add_zero]
    ring

theorem actual_axial_height_force_zero (T H δ : ℝ) :
    HasDerivAt (fun s=>axialWork T (H+s*δ) (-1) 0) 0 0 := by
  have h : (fun s : ℝ=>axialWork T (H+s*δ) (-1) 0)=(fun _ : ℝ=> -T) := by
    funext s
    norm_num [axialWork]
  rw [h]
  exact hasDerivAt_const 0 (-T)

def actualCoreDeficit (M r : ℝ) : ℝ := 2*Real.pi*r/M

theorem physical_deficit_from_measured_fixed_material
    (M J F r δ : ℝ) (hM : M≠0) (hJ : J≠0)
    (scale : F=M*J/(4*Real.pi)) (axial : 2*F*δ=J*r) :
    δ=actualCoreDeficit M r := by
  rw [scale] at axial
  unfold actualCoreDeficit
  field_simp [hM,Real.pi_pos.ne',hJ] at axial
  field_simp [hM]
  linear_combination (1/2:ℝ)*axial

theorem physical_total_copy_count {I : Type} [Fintype I]
    (M : ℝ) (hM : M≠0) (r : I→ℝ)
    (curvature : (∑ i,actualCoreDeficit M (r i))=4*Real.pi) :
    ∑ i,r i=2*M := by
  have hf : (∑ i,actualCoreDeficit M (r i))=(2*Real.pi/M)*(∑ i,r i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold actualCoreDeficit
    ring
  rw [hf] at curvature
  field_simp [hM] at curvature
  linarith only [curvature]

theorem critical_unit_and_four_subcritical_caps :
    1-(1:ℝ)/1=0 ∧ 1-(1:ℝ)/2>0 ∧
    actualCoreDeficit 2 1=Real.pi ∧
    (∑ _i : Fin 4,actualCoreDeficit 2 1)=4*Real.pi := by
  have hd : actualCoreDeficit 2 1=Real.pi := by unfold actualCoreDeficit; ring
  refine ⟨by norm_num,by norm_num,hd,?_⟩
  simp [hd,Finset.sum_const,nsmul_eq_mul]

#print axioms actual_axial_material_first_variation
#print axioms actual_axial_height_force_zero
#print axioms physical_deficit_from_measured_fixed_material
#print axioms physical_total_copy_count
#print axioms critical_unit_and_four_subcritical_caps
end SAQG.Full.Gravity.ProductScreen
