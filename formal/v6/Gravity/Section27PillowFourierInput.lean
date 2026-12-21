import Gravity.Section27PillowSameMean
import Gravity.Section27RectangularSpectrum

/-! Exact actual annular source, passed to the generic periodic
Fourier solver in normalized two coordinate axes. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set MeasureTheory Filter Function
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 900000

def originalAnnularFourierSource (F : ℝ) (v : Bool×Bool) (u : ℝ) (x : Plane) : ℝ :=
  actualPillowLiftedAnnularRHS F v u (x 0,x 1)

theorem original_annular_fourier_source_periodic (F : ℝ) (v : Bool×Bool) (u : ℝ) :
    LatticePeriodic (originalAnnularFourierSource F v u) := by
  have X : Periodic (originalAnnularFourierSource F v u) (Pi.single (0:Fin 2) 1) := by
    intro x
    unfold originalAnnularFourierSource
    simp only [Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (1:Fin 2)≠0),add_zero]
    exact actual_pillow_lifted_annular_rhs_periodic_x F v u (x 1) (x 0)
  have Y : Periodic (originalAnnularFourierSource F v u) (Pi.single (1:Fin 2) 1) := by
    intro x
    unfold originalAnnularFourierSource
    simp only [Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (0:Fin 2)≠1),add_zero]
    exact actual_pillow_lifted_annular_rhs_periodic_y F v u (x 0) (x 1)
  apply latticePeriodic_of_axes
  intro i
  fin_cases i
  · exact X
  · exact Y

theorem original_annular_fourier_source_smooth (F : ℝ) (v : Bool×Bool) (u : ℝ) :
    ContDiff ℝ ∞ (originalAnnularFourierSource F v u) := by
  have P : ContDiff ℝ ∞ (fun x : Plane=>(x 0,x 1)) := by fun_prop
  exact (actual_pillow_lifted_annular_rhs_smooth F v u).comp P

theorem original_annular_fourier_source_even (F : ℝ) (v : Bool×Bool) (u : ℝ) (x : Plane) :
    originalAnnularFourierSource F v u (-x)=originalAnnularFourierSource F v u x :=
  actual_pillow_lifted_annular_rhs_even F v u (x 0,x 1)

theorem original_annular_fourier_source_zero (F : ℝ) (v : Bool×Bool) (u : ℝ) :
    (∫ x in unitSquare,originalAnnularFourierSource F v u x)=0 := by
  let f := originalAnnularFourierSource F v u
  have P := original_annular_fourier_source_periodic F v u
  have E : descend f=actualPillowTorusAnnularRHS F v u := by
    funext z
    obtain ⟨x,rfl⟩ := wrap_surjective z
    rw [descend_wrap f P]
    exact (actual_pillow_torus_annular_rhs_wrap F v u x).symm
  rw [←meanReal_eq_unitSquare f P]
  unfold meanReal
  rw [E]
  exact actual_pillow_torus_annular_rhs_zero_mean F v u

#print axioms original_annular_fourier_source_periodic
#print axioms original_annular_fourier_source_smooth
#print axioms original_annular_fourier_source_even
#print axioms original_annular_fourier_source_zero
end
end SAQG.Full.Gravity.ProductScreen
