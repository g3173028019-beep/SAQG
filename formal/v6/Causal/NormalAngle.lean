import Causal.AngularRows
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! Lorentzian sign of wedge:angle from the developed normal plane.
This calculates the actual first derivative once the remaining projected
rays are given. It does not presume the sign from a Euclidean angle. -/
namespace SAQG.Causal
open Real Filter
open scoped Topology
noncomputable section

def spacelikeRay (scale sign rapidity : ℝ) : ℝ × ℝ :=
  (scale*sign*Real.sinh rapidity, scale*sign*Real.cosh rapidity)

def lorentzDot (a b : ℝ × ℝ) : ℝ := -a.1*b.1+a.2*b.2
def orientedDet (a b : ℝ × ℝ) : ℝ := a.1*b.2-a.2*b.1

theorem spacelike_gram (r s sign₁ sign₂ A B : ℝ) :
    lorentzDot (spacelikeRay r sign₁ A) (spacelikeRay s sign₂ B) =
    r*s*sign₁*sign₂*Real.cosh (B-A) := by
  simp only [lorentzDot,spacelikeRay,Real.cosh_sub]; ring

theorem spacelike_determinant (r s sign₁ sign₂ A B : ℝ) :
    orientedDet (spacelikeRay r sign₁ A) (spacelikeRay s sign₂ B) =
    -r*s*sign₁*sign₂*Real.sinh (B-A) := by
  simp only [orientedDet,spacelikeRay,Real.sinh_sub]; ring

def normalizeGram (u v g : ℝ) : ℝ := g/(√u*√v)
def bracket (u v g du dv dg : ℝ) : ℝ := dg-g/2*(du/u+dv/v)

private theorem diff_normalized_gram {u v g : ℝ→ℝ} {du dv dg t : ℝ}
    (hu : 0<u t) (hv : 0<v t) (DU : HasDerivAt u du t) (DV : HasDerivAt v dv t)
    (DG : HasDerivAt g dg t) :
    HasDerivAt (fun p => normalizeGram (u p) (v p) (g p))
      (bracket (u t) (v t) (g t) du dv dg/(√(u t)*√(v t))) t := by
  have rr : 0<√(u t) := Real.sqrt_pos.2 hu
  have ss : 0<√(v t) := Real.sqrt_pos.2 hv
  have ru := DU.sqrt hu.ne'
  have sv := DV.sqrt hv.ne'
  have deriv := DG.div (ru.mul sv) (mul_ne_zero rr.ne' ss.ne')
  unfold normalizeGram bracket
  convert deriv using 1
  simp only [Pi.mul_apply]
  field_simp [rr.ne',ss.ne',hu.ne',hv.ne']
  ring_nf
  rw [Real.sq_sqrt hu.le,Real.sq_sqrt hv.le]
  ring

/-- Exact wedge:angle derivative, assuming a smooth oriented branch of the
two rays and the correctly oriented positive developed volume. The normal
orientation equation is obtained from spacelike_determinant, separately
from the differential. -/
theorem wedge_angle_derivative {u v g θ : ℝ→ℝ}
    {du dv dg dθ t sign d V : ℝ}
    (hu : 0<u t) (hv : 0<v t) (hd : 0<d) (hV : 0<V)
    (DU : HasDerivAt u du t) (DV : HasDerivAt v dv t) (DG : HasDerivAt g dg t)
    (Dθ : HasDerivAt θ dθ t)
    (branch : (fun p => sign*Real.cosh (θ p)) =ᶠ[𝓝 t]
      (fun p => normalizeGram (u p) (v p) (g p)))
    (orientation : -(√(u t)*√(v t))*sign*Real.sinh (θ t) = V/d) :
    dθ = -(d/V)*bracket (u t) (v t) (g t) du dv dg := by
  have rr := (Real.sqrt_pos.2 hu).ne'
  have ss := (Real.sqrt_pos.2 hv).ne'
  have hs := ((Dθ.cosh).const_mul sign).congr_of_eventuallyEq branch.symm
  have hEq := hs.unique (diff_normalized_gram hu hv DU DV DG)
  have hEq' := (eq_div_iff (mul_ne_zero rr ss)).1 hEq
  have ho := (eq_div_iff hd.ne').1 orientation
  have C : dθ*V = -d*bracket (u t) (v t) (g t) du dv dg := by
    linear_combination -d*hEq' - dθ*ho
  rw [← neg_div, div_mul_eq_mul_div]
  exact (eq_div_iff hV.ne').2 C

#print axioms spacelike_determinant
#print axioms wedge_angle_derivative
end
end SAQG.Causal
