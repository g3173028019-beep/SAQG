import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! §24 original normalized basis of five real traceless strains. -/
noncomputable section
namespace SAQG.Full.Dynamics.AxialWindow

def axisReadings (x y z : ℝ) : Fin 5 → ℝ :=
  ![(x^2-y^2)/2,(x^2+y^2-2*z^2)/(2*Real.sqrt 3),x*y,x*z,y*z]

theorem five_actual_tracefree_contractions (x y z : ℝ) :
    (∑ a : Fin 5, (axisReadings x y z a)^2) = (x^2+y^2+z^2)^2/3 := by
  simp [Fin.sum_univ_succ,axisReadings]
  have hS : (Real.sqrt (3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt (3:ℝ)≠0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hn]
  nlinarith [congrArg (fun a : ℝ => a*(x^2+y^2+z^2)^2) hS,
    congrArg (fun a : ℝ => a*x^4) hS,congrArg (fun a : ℝ => a*y^4) hS,
    congrArg (fun a : ℝ => a*z^4) hS,congrArg (fun a : ℝ => a*x^2*y^2) hS,
    congrArg (fun a : ℝ => a*x^2*z^2) hS,congrArg (fun a : ℝ => a*y^2*z^2) hS]

theorem five_unit_axis_normalization (x y z : ℝ) (h : x^2+y^2+z^2=1) :
    (∑ a : Fin 5, (axisReadings x y z a)^2) = 1/3 := by
  rw [five_actual_tracefree_contractions,h,one_pow]

def lineSingletWeight (v nt ng : ℝ) : ℝ :=
  v*(3*nt/(4*Real.pi)+ng/(4*Real.pi))

theorem aligned_axial_budget (v nt ng R₂ F : ℝ)
    (h : lineSingletWeight v nt ng/3≤R₂) (hF : R₂≤F) :
    v*(nt/(4*Real.pi)+ng/(12*Real.pi)) ≤ R₂ ∧ R₂≤F := by
  have h' : lineSingletWeight v nt ng/3 =
      v*(nt/(4*Real.pi)+ng/(12*Real.pi)) := by unfold lineSingletWeight; ring
  exact ⟨h' ▸ h,hF⟩

theorem orientation_free_summed_budget {ι : Type*} [Fintype ι]
    (x y z w : ι→ℝ) (R : Fin 5 → ℝ)
    (hUnit : ∀ i, x i^2+y i^2+z i^2=1)
    (hRead : ∀ a, (∑ i, w i*(axisReadings (x i) (y i) (z i) a)^2)≤R a) :
    (∑ i, w i)/3≤∑ a, R a := by
  calc
    _ = ∑ i, ∑ a : Fin 5, w i*(axisReadings (x i) (y i) (z i) a)^2 := by
      simp_rw [← Finset.mul_sum, five_unit_axis_normalization _ _ _ (hUnit _)]
      rw [← Finset.sum_mul]
      ring
    _ = ∑ a : Fin 5, ∑ i, w i*(axisReadings (x i) (y i) (z i) a)^2 := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun a _ => hRead a)

#print axioms five_actual_tracefree_contractions
#print axioms five_unit_axis_normalization
#print axioms aligned_axial_budget
#print axioms orientation_free_summed_budget
end SAQG.Full.Dynamics.AxialWindow
