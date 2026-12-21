import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! §25 share:weights, literal infinite-line positive pressure cuts.
The scalar and nonchiral Majorana weights are per real species. The
four-species sum uses two of each, at their own independently fixed masses.
No response from a finite circle or an unprescribed divider is substituted. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SAQG.Full.Dynamics.PressureLineMoments

def speed (y s : ℝ) := Real.sqrt (1-4*y/s)
def scalarCut (y s : ℝ) := 2*y^2/(s*speed y s)
def majoranaCut (y s : ℝ) := y*speed y s/2

def pressureMoment (f : ℝ → ℝ) (y : ℝ) (order : ℕ) :=
  ∫ s in Ioi (4*y), f s/(2*Real.pi*s^order)

private def chart (y t : ℝ) := 4*y/(1-t^2)
private def chartDeriv (y t : ℝ) := 8*y*t/(1-t^2)^2

private theorem chartDen (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < 1-t^2 := by
  nlinarith [ht.1,ht.2,mul_pos (sub_pos.mpr ht.2) (add_pos zero_lt_one ht.1)]

private theorem chart_deriv (y t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (chart y) (chartDeriv y t) t := by
  have H := (hasDerivAt_const t (4*y)).div
    ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)) (chartDen t ht).ne'
  convert H using 1
  · rfl
  · unfold chartDeriv
    simp only [id_eq,Nat.cast_ofNat,zero_mul,sub_zero,mul_one,pow_one,Pi.sub_apply,Pi.pow_apply]
    ring

private theorem chart_strictMono (y : ℝ) (hy : 0 < y) :
    StrictMonoOn (chart y) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro t ht
    exact (chart_deriv y t ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht₀ : t ∈ Ioo (0:ℝ) 1 := interior_subset ht
    rw [(chart_deriv y t ht₀).deriv]
    unfold chartDeriv
    have hp := ht₀.1
    exact div_pos (mul_pos (mul_pos (by norm_num) hy) hp) (sq_pos_of_pos (chartDen t ht₀))

private theorem chart_image (y : ℝ) (hy : 0 < y) :
    chart y '' Ioo (0:ℝ) 1 = Ioi (4*y) := by
  ext s
  constructor
  · rintro ⟨t,ht,rfl⟩
    change 4*y < 4*y/(1-t^2)
    apply (lt_div_iff₀ (chartDen t ht)).2
    have hp := mul_pos (by positivity : 0<4*y) (sq_pos_of_pos ht.1)
    nlinarith
  · intro hs
    have hsy : 4*y<s := hs
    have hs₀ : 0<s := by linarith
    have hq : 0<1-4*y/s := sub_pos.2 ((div_lt_one hs₀).2 hsy)
    have hr : 1-4*y/s<1 := by
      have H : 0<4*y/s := by positivity
      linarith
    let t := speed y s
    have ht₀ : 0<t := Real.sqrt_pos.2 hq
    have ht₁ : t<1 := by
      have H := Real.sqrt_lt_sqrt hq.le hr
      simpa [t,speed] using H
    refine ⟨t,⟨ht₀,ht₁⟩,?_⟩
    unfold chart
    have e : t^2 = 1-4*y/s := Real.sq_sqrt hq.le
    rw [e,show 1-(1-4*y/s)=4*y/s by ring]
    field_simp [hy.ne',hs₀.ne']

private theorem speed_chart (y t : ℝ) (hy : 0 < y) (ht : t ∈ Ioo (0:ℝ) 1) :
    speed y (chart y t) = t := by
  have e : 1-4*y/chart y t=t^2 := by
    unfold chart
    field_simp [hy.ne',(chartDen t ht).ne']
    <;> ring
  unfold speed
  rw [e,Real.sqrt_sq_eq_abs,abs_of_nonneg ht.1.le]

private theorem pressure_substitution (f : ℝ→ℝ) (y : ℝ) (hy : 0<y) (n : ℕ) :
    pressureMoment f y n =
      ∫ t in Ioo (0:ℝ) 1, chartDeriv y t * (f (chart y t)/(2*Real.pi*(chart y t)^n)) := by
  unfold pressureMoment
  rw [← chart_image y hy, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t ht => (chart_deriv y t ht).hasDerivWithinAt) (chart_strictMono y hy).injOn]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have h₀ : 0≤chartDeriv y t := by unfold chartDeriv; have H := ht.1; positivity
  simp [abs_of_nonneg h₀,smul_eq_mul]

private theorem even_poly_integral (A B C : ℝ) :
    (∫ t in Ioo (0:ℝ) 1, A + B*t^2+C*t^4) = A+B/3+C/5 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have H₀ : IntervalIntegrable (fun _ : ℝ => A) volume 0 1 := intervalIntegrable_const
  have H₂ : IntervalIntegrable (fun t : ℝ => B*t^2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
  have H₄ : IntervalIntegrable (fun t : ℝ => C*t^4) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (H₀.add H₂) H₄,intervalIntegral.integral_add H₀ H₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_pow,intervalIntegral.integral_const]
  norm_num
  <;> ring

private theorem scalar_weight_chart (y t : ℝ) (hy : 0<y) (ht : t ∈ Ioo (0:ℝ) 1) :
    chartDeriv y t*(scalarCut y (chart y t)/(2*Real.pi*(chart y t)^2)) =
    1/(8*Real.pi) - t^2/(8*Real.pi) := by
  unfold scalarCut
  rw [speed_chart y t hy ht]
  unfold chartDeriv chart
  field_simp [hy.ne',ht.1.ne',(chartDen t ht).ne',Real.pi_ne_zero]
  <;> ring

private theorem majorana_weight_chart (y t : ℝ) (hy : 0<y) (ht : t ∈ Ioo (0:ℝ) 1) :
    chartDeriv y t*(majoranaCut y (chart y t)/(2*Real.pi*(chart y t)^2)) =
    t^2/(8*Real.pi) := by
  unfold majoranaCut
  rw [speed_chart y t hy ht]
  unfold chartDeriv chart
  field_simp [hy.ne',(chartDen t ht).ne',Real.pi_ne_zero]
  <;> ring

private theorem scalar_chi_chart (y t : ℝ) (hy : 0<y) (ht : t ∈ Ioo (0:ℝ) 1) :
    chartDeriv y t*(scalarCut y (chart y t)/(2*Real.pi*(chart y t)^3)) =
    (1-2*t^2+t^4)/(32*Real.pi*y) := by
  unfold scalarCut
  rw [speed_chart y t hy ht]
  unfold chartDeriv chart
  field_simp [hy.ne',ht.1.ne',(chartDen t ht).ne',Real.pi_ne_zero]
  <;> ring

private theorem majorana_chi_chart (y t : ℝ) (hy : 0<y) (ht : t ∈ Ioo (0:ℝ) 1) :
    chartDeriv y t*(majoranaCut y (chart y t)/(2*Real.pi*(chart y t)^3)) =
    (t^2-t^4)/(32*Real.pi*y) := by
  unfold majoranaCut
  rw [speed_chart y t hy ht]
  unfold chartDeriv chart
  field_simp [hy.ne',(chartDen t ht).ne',Real.pi_ne_zero]
  <;> ring

theorem actual_scalar_pressure_moments (y : ℝ) (hy : 0<y) :
    pressureMoment (scalarCut y) y 2 = 1/(12*Real.pi) ∧
      pressureMoment (scalarCut y) y 3 = 1/(60*Real.pi*y) := by
  constructor
  · rw [pressure_substitution _ y hy]
    calc
      _ = ∫ t in Ioo (0:ℝ) 1, 1/(8*Real.pi) + (-1/(8*Real.pi))*t^2+0*t^4 := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        dsimp only
        rw [scalar_weight_chart y t hy ht]
        ring
      _ = _ := by rw [even_poly_integral]; ring
  · rw [pressure_substitution _ y hy]
    calc
      _ = ∫ t in Ioo (0:ℝ) 1, 1/(32*Real.pi*y) + (-2/(32*Real.pi*y))*t^2+(1/(32*Real.pi*y))*t^4 := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        dsimp only
        rw [scalar_chi_chart y t hy ht]
        ring
      _ = _ := by rw [even_poly_integral]; ring

theorem actual_majorana_pressure_moments (y : ℝ) (hy : 0<y) :
    pressureMoment (majoranaCut y) y 2 = 1/(24*Real.pi) ∧
      pressureMoment (majoranaCut y) y 3 = 1/(240*Real.pi*y) := by
  constructor
  · rw [pressure_substitution _ y hy]
    calc
      _ = ∫ t in Ioo (0:ℝ) 1, 0 + (1/(8*Real.pi))*t^2+0*t^4 := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        dsimp only
        rw [majorana_weight_chart y t hy ht]
        ring
      _ = _ := by rw [even_poly_integral]; ring
  · rw [pressure_substitution _ y hy]
    calc
      _ = ∫ t in Ioo (0:ℝ) 1, 0 + (1/(32*Real.pi*y))*t^2+(-1/(32*Real.pi*y))*t^4 := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        dsimp only
        rw [majorana_chi_chart y t hy ht]
        ring
      _ = _ := by rw [even_poly_integral]; ring

theorem quartet_mass_independent_pressure (a b c d : ℝ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    pressureMoment (scalarCut a) a 2 + pressureMoment (scalarCut b) b 2 +
       pressureMoment (majoranaCut c) c 2 + pressureMoment (majoranaCut d) d 2 = 1/(4*Real.pi) := by
  rw [(actual_scalar_pressure_moments a ha).1,(actual_scalar_pressure_moments b hb).1,
    (actual_majorana_pressure_moments c hc).1,(actual_majorana_pressure_moments d hd).1]
  ring

theorem equal_gap_pressure_density (y s : ℝ) (hy : 0<y) (hs : 4*y<s) :
    2*scalarCut y s + 2*majoranaCut y s = y/speed y s := by
  have hs₀ : 0<s := by linarith
  have H : 0<1-4*y/s := sub_pos.2 ((div_lt_one hs₀).2 hs)
  have hv : 0<speed y s := Real.sqrt_pos.2 H
  have hvs : (speed y s)^2=1-4*y/s := Real.sq_sqrt H.le
  field_simp [hs₀.ne'] at hvs
  unfold scalarCut majoranaCut
  field_simp [hv.ne',hs₀.ne']
  <;> nlinarith [hvs]

#print axioms actual_scalar_pressure_moments
#print axioms actual_majorana_pressure_moments
#print axioms quartet_mass_independent_pressure
#print axioms equal_gap_pressure_density

end SAQG.Full.Dynamics.PressureLineMoments
