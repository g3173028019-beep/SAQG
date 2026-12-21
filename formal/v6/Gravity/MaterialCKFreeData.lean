import Gravity.MaterialCKTemporalJoint
import Gravity.MaterialExteriorCutoff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! §9 lines 2596, 2667, 2695–2715 and 2728–2782. These are the
source's actual angular launch drive and free acceleration increments,
not a globally chosen solution. Each chosen increment is analytic and
has the exact registered return; the jets of the static source g_yy
are ordinary derivatives of the actual quadratic quiet radius. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 890000
open Set
open scoped Matrix
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.QuietMaterialReference

def launchHarmonic (n : ℕ) (α x y : ℝ) : ℝ := (1+α*x)*Real.cos (n*y)/n

def sourceZLaunch (n : ℕ) (δ y : ℝ) : ℝ := δ*Real.sin (n*y)/n

def sourceTLaunch (n : ℕ) (ε α x y : ℝ) : ℝ := ε*launchHarmonic n α x y

def sourceTemporalPIncrement (n : ℕ) (ε ζ τ₁ t y : ℝ) : ℝ :=
  2*ε*ζ*Real.sin (n*y)+τ₁*t^2/2

def sourceTemporalCompletionIncrement (w τ₂ t : ℝ) : ℝ := w+τ₂*t^2/2

theorem original_source_b0_n_one (α x y : ℝ) :
    launchHarmonic 1 α x y=(1+α*x)*Real.cos y := by simp [launchHarmonic]

private theorem actual_sin_harmonic_return (n : ℕ) (y : ℝ) :
    Real.sin ((n:ℝ)*(y+2*Real.pi))=Real.sin (n*y) := by
  rw [mul_add,Real.sin_add_nat_mul_two_pi]

private theorem actual_cos_harmonic_return (n : ℕ) (y : ℝ) :
    Real.cos ((n:ℝ)*(y+2*Real.pi))=Real.cos (n*y) := by
  rw [mul_add,Real.cos_add_nat_mul_two_pi]

theorem original_source_launch_and_drive_are_periodic (n : ℕ) (δ ε α x ζ τ₁ t : ℝ) :
    Function.Periodic (sourceZLaunch n δ) (2*Real.pi) ∧
    Function.Periodic (sourceTLaunch n ε α x) (2*Real.pi) ∧
    Function.Periodic (sourceTemporalPIncrement n ε ζ τ₁ t) (2*Real.pi) := by
  refine ⟨?_,?_,?_⟩ <;> intro y
  · simp only [sourceZLaunch, actual_sin_harmonic_return]
  · simp only [sourceTLaunch,launchHarmonic,actual_cos_harmonic_return]
  · simp only [sourceTemporalPIncrement,actual_sin_harmonic_return]

private theorem linear_harmonic_axis (n : ℕ) (y : ℝ) :
    HasDerivAt (fun r : ℝ=>(n:ℝ)*r) (n:ℝ) y := by
  have h := (hasDerivAt_id y).const_mul (n:ℝ)
  change HasDerivAt (fun r : ℝ=>(n:ℝ)*r) ((n:ℝ)*1) y at h
  rwa [mul_one] at h

private theorem actual_sin_harmonic_derivative (n : ℕ) (y : ℝ) :
    HasDerivAt (fun r : ℝ=>Real.sin (n*r)) (Real.cos (n*y)*n) y :=
  (Real.hasDerivAt_sin ((n:ℝ)*y)).comp y
    (linear_harmonic_axis n y)

private theorem actual_cos_harmonic_derivative (n : ℕ) (y : ℝ) :
    HasDerivAt (fun r : ℝ=>Real.cos (n*r)) (-Real.sin (n*y)*n) y :=
  (Real.hasDerivAt_cos ((n:ℝ)*y)).comp y
    (linear_harmonic_axis n y)

theorem original_actual_source_launch_derivatives (n : ℕ) (hn : n≠0) (δ ε α x y : ℝ) :
    HasDerivAt (sourceZLaunch n δ) (δ*Real.cos (n*y)) y ∧
    HasDerivAt (sourceTLaunch n ε α x) (-ε*(1+α*x)*Real.sin (n*y)) y := by
  have h : (n:ℝ)≠0 := by exact_mod_cast hn
  have hs := ((actual_sin_harmonic_derivative n y).const_mul δ).div_const (n:ℝ)
  have hc := (((actual_cos_harmonic_derivative n y).const_mul (1+α*x)).div_const (n:ℝ)).const_mul ε
  have hs' : δ*(Real.cos (n*y)*n)/n=δ*Real.cos (n*y) := by field_simp
  have hc' : ε*((1+α*x)*(-Real.sin (n*y)*n)/n)=-ε*(1+α*x)*Real.sin (n*y) := by field_simp
  exact ⟨hs' ▸ hs,hc' ▸ hc⟩

theorem original_actual_source_P_drive_y_derivative (n : ℕ) (ε ζ τ₁ t y : ℝ) :
    HasDerivAt (sourceTemporalPIncrement n ε ζ τ₁ t) (2*ε*ζ*(n:ℝ)*Real.cos (n*y)) y := by
  have h := ((actual_sin_harmonic_derivative n y).const_mul (2*ε*ζ)).add_const (τ₁*t^2/2)
  have h' : 2*ε*ζ*(Real.cos (n*y)*n)=2*ε*ζ*(n:ℝ)*Real.cos (n*y) := by ring
  exact h' ▸ h

private theorem harmonic_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : X} {y : X→ℝ} (hy : AnalyticAt ℝ y p) (n : ℕ) :
    AnalyticAt ℝ (fun q=>Real.sin (n*y q)) p ∧ AnalyticAt ℝ (fun q=>Real.cos (n*y q)) p := by
  have hn : AnalyticAt ℝ (fun _ : X=>(n:ℝ)) p := analyticAt_const
  exact ⟨Real.analyticAt_sin.comp (hn.mul hy),Real.analyticAt_cos.comp (hn.mul hy)⟩

theorem original_actual_source_free_choices_jointly_analytic
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : X}
    (n : ℕ) {δ ε α x ζ τ₁ τ₂ t y w : X→ℝ}
    (hδ : AnalyticAt ℝ δ p) (hε : AnalyticAt ℝ ε p) (hα : AnalyticAt ℝ α p)
    (hx : AnalyticAt ℝ x p) (hζ : AnalyticAt ℝ ζ p) (h1 : AnalyticAt ℝ τ₁ p)
    (h2 : AnalyticAt ℝ τ₂ p) (ht : AnalyticAt ℝ t p) (hy : AnalyticAt ℝ y p) (hw : AnalyticAt ℝ w p) :
    AnalyticAt ℝ (fun q=>sourceZLaunch n (δ q) (y q)) p ∧
    AnalyticAt ℝ (fun q=>sourceTLaunch n (ε q) (α q) (x q) (y q)) p ∧
    AnalyticAt ℝ (fun q=>sourceTemporalPIncrement n (ε q) (ζ q) (τ₁ q) (t q) (y q)) p ∧
    AnalyticAt ℝ (fun q=>sourceTemporalCompletionIncrement (w q) (τ₂ q) (t q)) p := by
  obtain ⟨hs,hc⟩ := harmonic_analytic hy n
  have ha : AnalyticAt ℝ (fun q=>1+α q*x q) p := analyticAt_const.add (hα.mul hx)
  have htwo : AnalyticAt ℝ (fun _ : X=>(2:ℝ)) p := analyticAt_const
  exact ⟨(hδ.mul hs).div_const,hε.mul ((ha.mul hc).div_const),
    ((((htwo.mul hε).mul hζ).mul hs).add ((h1.mul (ht.pow 2)).div_const)),
    hw.add ((h2.mul (ht.pow 2)).div_const)⟩

/-- The actual quiet g_yy jet, not an independent sampling variable. -/
theorem original_static_product_gYY_two_derivatives (S₀ x : ℝ) (h : S₀≠0) :
    HasDerivAt (fun s=>S S₀ s ^ 2) (-x+x^3/(4*S₀^2)) x ∧
    HasDerivAt (fun s=>-s+s^3/(4*S₀^2)) (-1+3*x^2/(4*S₀^2)) x := by
  have hbase := (((hasDerivAt_id x).fun_pow 2).div_const (4*S₀)).const_sub S₀
  have h₁ := hbase.fun_pow 2
  have h₂ := (hasDerivAt_id x).neg.fun_add (((hasDerivAt_id x).fun_pow 3).div_const (4*S₀^2))
  have hE : 2*(S₀-x^2/(4*S₀))^1*(-(2*x^1*1/(4*S₀)))=(-x+x^3/(4*S₀^2)) := by
    field_simp
    ring
  have hF : -1+(3*x^2*1)/(4*S₀^2)=-1+3*x^2/(4*S₀^2) := by ring
  change HasDerivAt (fun s=>S S₀ s ^ 2) (2*(S₀-x^2/(4*S₀))^1*(-(2*x^1*1/(4*S₀)))) x at h₁
  change HasDerivAt (fun s=>-s+s^3/(4*S₀^2)) (-1+(3*x^2*1)/(4*S₀^2)) x at h₂
  exact ⟨hE ▸ h₁,hF ▸ h₂⟩

#print axioms original_source_b0_n_one
#print axioms original_source_launch_and_drive_are_periodic
#print axioms original_actual_source_launch_derivatives
#print axioms original_actual_source_P_drive_y_derivative
#print axioms original_actual_source_free_choices_jointly_analytic
#print axioms original_static_product_gYY_two_derivatives
end SAQG.Sections.Gravity.MaterialGramConnection
