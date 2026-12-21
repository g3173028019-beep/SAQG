import Gravity.Section27Ricci
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! From the actual screen metric determinant to the divergence density.
This is the geometric link needed before the rectangular Stokes theorem
can be applied to the manuscript’s Laplace–Beltrami expression. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace SAQG.Full.Gravity.ProductScreen

def detScreen (D : Fields) (p : Point) : ℝ :=
  D.h p.xy 0 0*D.h p.xy 1 1-D.h p.xy 0 1*D.h p.xy 1 0

def areaDensity (D : Fields) (p : Point) : ℝ := Real.sqrt (detScreen D p)

def areaGradFlux (D : Fields) (p : Point) (i : SIndices) : ℝ :=
  areaDensity D p*gradH D p i

theorem screen_syms_in_derivative (D : Fields) (p : Point) (d i j : SIndices) :
    dh D p d i j=dh D p d j i := by
  unfold dh partialScreen
  congr 1
  exact funext fun t=>D.h_sym _ i j

theorem actual_screen_trace_connection (D : Fields) (p : Point) (j : SIndices) :
    s2 (fun i=>gammaBar D p i i j)=(1/2:ℝ)*s2 (fun i=>s2 (fun l=>D.hi p.xy i l*dh D p j l i)) := by
  have hi := D.hi_sym p.xy 0 1
  have hh (d : SIndices) := screen_syms_in_derivative D p d 0 1
  simp only [gammaBar,s2]
  fin_cases j <;>
    first
    | linear_combination
        ((dh D p 0 0 0-dh D p 1 0 0)/2)*hi
    | rw [←hi]
      ring1
    | linear_combination ((dh D p 0 0 0-dh D p 1 0 0)/2)*hi

theorem actual_screen_det_derivative (D : Fields) (p : Point) (i : SIndices) :
    let a := D.h p.xy 0 0
    let b := D.h p.xy 0 1
    let c := D.h p.xy 1 0
    let d := D.h p.xy 1 1
    HasDerivAt (fun t=>detScreen D (shift p (liftIndex i) t))
      (dh D p i 0 0*d+a*dh D p i 1 1-(dh D p i 0 1*c+b*dh D p i 1 0)) 0 := by
  intro a b c d
  have hbase (j k : SIndices) :
      HasDerivAt (fun t=>D.h (shiftScreen p.xy i t) j k) (dh D p i j k) 0 :=
    (D.h_smooth p.xy i j k).differentiable (by norm_num : (2:WithTop ℕ∞)≠0) 0 |>.hasDerivAt
  have hs (t : ℝ) : (shift p (liftIndex i) t).xy=shiftScreen p.xy i t := by
    fin_cases i <;> simp [shift,liftIndex,shiftScreen,Point.xy,Fin.ext_iff]
  simp_rw [detScreen,hs]
  have h := HasDerivAt.fun_sub (HasDerivAt.fun_mul (hbase 0 0) (hbase 1 1))
    (HasDerivAt.fun_mul (hbase 0 1) (hbase 1 0))
  have hh : shiftScreen p.xy i 0=p.xy := by fin_cases i <;> simp [shiftScreen,Point.xy,Fin.ext_iff]
  simpa only [hh,a,b,c,d] using h

private theorem screen_det_cofactor (D : Fields) (p : Point) :
    let Q := detScreen D p
    Q*D.hi p.xy 0 0=D.h p.xy 1 1 ∧
    Q*D.hi p.xy 0 1= -D.h p.xy 0 1 ∧
    Q*D.hi p.xy 1 0= -D.h p.xy 1 0 ∧
    Q*D.hi p.xy 1 1=D.h p.xy 0 0 := by
  intro Q
  have h₀ := D.inv_right p.xy 0 0
  have h₁ := D.inv_right p.xy 0 1
  have h₂ := D.inv_right p.xy 1 0
  have h₃ := D.inv_right p.xy 1 1
  norm_num [Fin.sum_univ_two,Fin.ext_iff] at h₀ h₁ h₂ h₃
  refine ⟨?_,?_,?_,?_⟩
  · change detScreen D p*D.hi p.xy 0 0=_
    unfold detScreen
    linear_combination (D.h p.xy 1 1)*h₀-(D.h p.xy 0 1)*h₂
  · change detScreen D p*D.hi p.xy 0 1=_
    unfold detScreen
    linear_combination (D.h p.xy 1 1)*h₁-(D.h p.xy 0 1)*h₃
  · change detScreen D p*D.hi p.xy 1 0=_
    unfold detScreen
    linear_combination (D.h p.xy 0 0)*h₂-(D.h p.xy 1 0)*h₀
  · change detScreen D p*D.hi p.xy 1 1=_
    unfold detScreen
    linear_combination (D.h p.xy 0 0)*h₃-(D.h p.xy 1 0)*h₁

theorem actual_area_derivative_trace (D : Fields) (p : Point) (i : SIndices)
    (hdet : 0<detScreen D p) :
    HasDerivAt (fun t=>areaDensity D (shift p (liftIndex i) t))
      (areaDensity D p*s2 (fun k=>gammaBar D p k k i)) 0 := by
  have hc := screen_det_cofactor D p
  have hS : 0<areaDensity D p := Real.sqrt_pos.mpr hdet
  have hSq : (areaDensity D p)^2=detScreen D p := Real.sq_sqrt hdet.le
  have h := actual_screen_det_derivative D p i
  dsimp only at h hc
  have hn : detScreen D (shift p (liftIndex i) 0)≠0 := by rw [shift_zero]; exact hdet.ne'
  have hd := h.sqrt hn
  have he : ((dh D p i 0 0*D.h p.xy 1 1+D.h p.xy 0 0*dh D p i 1 1) -
      (dh D p i 0 1*D.h p.xy 1 0+D.h p.xy 0 1*dh D p i 1 0)) =
      detScreen D p*s2 (fun k=>s2 (fun l=>D.hi p.xy k l*dh D p i l k)) := by
    simp only [s2]
    linear_combination -(dh D p i 0 0)*hc.1-(dh D p i 1 0)*hc.2.1-
      (dh D p i 0 1)*hc.2.2.1-(dh D p i 1 1)*hc.2.2.2
  rw [actual_screen_trace_connection]
  conv at hd => simp only [shift_zero,he]
  change HasDerivAt (fun t=>Real.sqrt (detScreen D (shift p (liftIndex i) t))) _ 0
  convert hd using 1
  change _ = (detScreen D p * s2 _) / (2 * areaDensity D p)
  rw [←hSq]
  field_simp [hS.ne'] <;> ring

theorem actual_weighted_laplacian_is_flux_divergence (D : Fields) (p : Point)
    (hdet : 0<detScreen D p)
    (hgrad : ∀ i : SIndices,
      DifferentiableAt ℝ (fun t=>gradH D (shift p (liftIndex i) t) i) 0) :
    areaDensity D p*screenLaplacian D p=
      s2 (fun i=>coordDeriv (fun q=>areaGradFlux D q i) p (liftIndex i)) := by
  have hd (i : SIndices) :
      coordDeriv (fun q=>areaGradFlux D q i) p (liftIndex i)=
        areaDensity D p*s2 (fun k=>gammaBar D p k k i)*gradH D p i+
        areaDensity D p*coordDeriv (fun q=>gradH D q i) p (liftIndex i) := by
    have h := HasDerivAt.fun_mul (actual_area_derivative_trace D p i hdet) (hgrad i).hasDerivAt
    have hd := h.deriv
    simpa only [coordDeriv,areaGradFlux,shift_zero] using hd
  simp only [screenLaplacian,s2,hd]
  ring

#print axioms screen_syms_in_derivative
#print axioms actual_screen_trace_connection
#print axioms actual_screen_det_derivative
#print axioms actual_area_derivative_trace
#print axioms actual_weighted_laplacian_is_flux_divergence
end SAQG.Full.Gravity.ProductScreen
