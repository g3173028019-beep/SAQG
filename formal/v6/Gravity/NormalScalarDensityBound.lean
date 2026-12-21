import Gravity.NormalScalarDensity

/-! Scale estimate for the smooth coordinate Einstein-Hilbert density:
the connection-squared and differentiated-inverse terms actually have
two first-derivative factors. No bound on their curvature is assumed. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000

private theorem abs_sumFin4 (x : Fin 4 → ℝ) (B : ℝ) (h : ∀ i, |x i|≤B) :
    |∑ i : Fin 4,x i|≤4*B := by
  calc
    _ ≤ ∑ i : Fin 4,|x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4,B := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

/-- Smooth metric coordinate density compared to the constant inverse
background contraction through the actual second metric jet. The
bounds are on the metric jets, inverse differences and volume-factor
differences, not on a curvature or action value. -/
theorem normal_scalar_density_remainder
    (μ μ₀ : ℝ) (U U₀ : MetricComponents) (p : FirstMetricJet) (H : SecondMetricJet)
    (r M K D B I W : ℝ)
    (hr : 0≤r) (hM : 0≤M) (hK : 0≤K) (hD : 0≤D) (hB : 0≤B) (hI : 0≤I) (hW : 0≤W)
    (hμ : |μ|≤M) (hμnear : |μ-μ₀|≤W*r^2)
    (hU : ∀ i j,|U i j|≤K) (hU₀ : ∀ i j,|U₀ i j|≤K)
    (hUclose : ∀ i j,|U i j-U₀ i j|≤I*r^2)
    (hp : ∀ d i j,|p d i j|≤D*r) (hH : ∀ d e i j,|H d e i j|≤B) :
    |smoothScalarDensity μ U p H-flatScalarDensity μ₀ U₀ H|≤
      16*(M*K*(1920*K^2*D^2)+M*K*(48*I*B)+M*I*(48*K*B)+W*K*(48*K*B))*r^2 := by
  let C := M*K*(1920*K^2*D^2)+M*K*(48*I*B)+M*I*(48*K*B)+W*K*(48*K*B)
  have hq := quadraticRicci_bound U p K (D*r) hK (mul_nonneg hD hr) hU hp
  have hlin := linearRicci_bound U₀ H K B hK hU₀ hH
  have hld (i j : Fin 4) : |linearRicci U H i j-linearRicci U₀ H i j|≤48*(I*r^2)*B := by
    rw [linearRicci_sub]
    exact linearRicci_bound (U-U₀) H (I*r^2) B (by positivity) hUclose hH i j
  have he (i j : Fin 4) : |μ*U i j*(linearRicci U H i j+quadraticRicci U p i j)-
    μ₀*U₀ i j*linearRicci U₀ H i j|≤C*r^2 := by
    let q := quadraticRicci U p i j
    let l := linearRicci U H i j
    let l₀ := linearRicci U₀ H i j
    let u := U i j
    let u₀ := U₀ i j
    change |μ*u*(l+q)-μ₀*u₀*l₀|≤_
    rw [show μ*u*(l+q)-μ₀*u₀*l₀ =
      μ*u*q+μ*u*(l-l₀)+μ*(u-u₀)*l₀+(μ-μ₀)*u₀*l₀ by ring]
    calc
      _ ≤ (|μ*u*q|+|μ*u*(l-l₀)|)+|μ*(u-u₀)*l₀|+|(μ-μ₀)*u₀*l₀| :=
        (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ (M*K*(1920*K^2*(D*r)^2)+M*K*(48*(I*r^2)*B))+
          M*(I*r^2)*(48*K*B)+(W*r^2)*K*(48*K*B) := by
        simp only [abs_mul]
        exact add_le_add (add_le_add
          (add_le_add
            (mul_le_mul (mul_le_mul hμ (hU i j) (abs_nonneg _) hM) (hq i j) (abs_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul hμ (hU i j) (abs_nonneg _) hM) (hld i j) (abs_nonneg _) (by positivity)))
          (mul_le_mul (mul_le_mul hμ (hUclose i j) (abs_nonneg _) hM) (hlin i j) (abs_nonneg _) (by positivity)))
          (mul_le_mul (mul_le_mul hμnear (hU₀ i j) (abs_nonneg _) (by positivity))
            (hlin i j) (abs_nonneg _) (by positivity))
      _ = _ := by dsimp [C]; ring
  unfold smoothScalarDensity flatScalarDensity
  simp only [←Finset.sum_sub_distrib]
  have h := abs_sumFin4 _ (4*(C*r^2))
    (fun i => abs_sumFin4 _ _ (he i))
  change _ ≤ 16*C*r^2
  exact h.trans_eq (by ring)

end
end SAQG.Sections.Gravity.ReggeInterpolation
