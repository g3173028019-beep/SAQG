import Causal.Refinement
import Causal.MovingCut
/-! Shape-preserving rescaling of the actual printed clock integral,
RMS-width and relative momentum stroke, and quantitative step-count budget. -/
namespace SAQG.Causal.Section12
open MeasureTheory
open scoped Interval
noncomputable section
set_option maxHeartbeats 510000
theorem scaled_clock_density (C a E Z p R c : ℝ) (HR : R≠0) (hc : c≠0) :
    R*heightRate (R^3*C/c) a (R^2*E) (R^2*Z) (R*p)=heightRate C a E Z p/c := by
  unfold heightRate
  rw [show R^2*E+a*(R*p)^2=R^2*(E+a*p^2) by ring]
  by_cases ep : E+a*p^2=0
  · simp [ep]
  by_cases pp : p=0
  · simp [pp]
  field_simp [HR,hc,ep,pp] <;> ring

theorem shape_refined_time (C a E Z x y R c : ℝ) (HR : 0<R) (hc : 0<c) :
    refinedInterval (R^3*C/c) a (R^2*E) (R^2*Z) (R*x) (R*y)=refinedInterval C a E Z x y/c := by
  unfold refinedInterval
  rw [←intervalIntegral.smul_integral_comp_mul_left (heightRate (R^3*C/c) a (R^2*E) (R^2*Z)) R]
  change R*(∫ p in x..y,heightRate _ _ _ _ (R*p))=_
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_div]
  simp_rw [scaled_clock_density _ _ _ _ _ _ _ HR.ne' hc.ne']

theorem minimax_shape_scaling (h c K : ℝ) (H : 0<h) (C : 0<c) (P : 0<K) :
    √(h*(K/c)/2)=√(K/2)*√(h/c) := by
  rw [←Real.sqrt_mul (by positivity : 0≤K/2)];congr 1 <;> ring

theorem relative_stroke_shape (h c R T V a x y L : ℝ) (H : 0<h) (C : 0<c) (r : 0<R)
    (t : 0<T) (A : a≠0) (X : x≠0) (Y : y≠0) (G : L≠0) :
    (8*(R^3*V)/(9*c*a*(R*x)*(R*y)*(R^2*L)))*√(h/(T/c))=
      (8*V/(9*a*x*y*L*√T))*√(h/c)/R := by
  have K : h/(T/c)=c^2*(h/c)/T := by field_simp <;> ring
  rw [K,Real.sqrt_div (by positivity),Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq C.le]
  field_simp [r.ne',C.ne',A,X,Y,G,(Real.sqrt_pos.mpr t).ne'] <;> ring

theorem step_count_budget (h c R D₀ K N tolerance : ℝ) (H : 0<h) (C : 0<c) (r : 0<R)
    (d : 0<D₀) (k : 0<K) (n : 0<N) (T : 0<tolerance) :
    √((h*K/(c*R))/(R*D₀/N))<tolerance ↔ N<tolerance^2*D₀*c*R^2/(h*K) := by
  rw [Real.sqrt_lt' T]
  have Id : (h*K/(c*R))/(R*D₀/N)=(h*K*N)/(D₀*c*R^2) := by field_simp <;> ring
  rw [Id,div_lt_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  constructor <;> intro e <;> nlinarith only [e]
#print axioms shape_refined_time
#print axioms minimax_shape_scaling
#print axioms relative_stroke_shape
#print axioms step_count_budget
end
end SAQG.Causal.Section12
