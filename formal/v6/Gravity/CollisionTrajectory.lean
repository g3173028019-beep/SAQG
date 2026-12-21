import Gravity.CollisionMatter
import Gravity.CollisionRectangle
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Determinant

/-! Original §28 loaded coordinate readout. Actual derivatives of the trajectory
determine the Jacobian used by the Bochner change of variables. The two formulas
describe the same positive shared mixed source, not an equality of arbitrary
integral observations. -/
namespace SAQG.Sections.Gravity.Collision
open MeasureTheory Set Matrix Module
open scoped Interval
noncomputable section

def LoadedChartJet.differential (R : LoadedChartJet) : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) :=
  (R.uξ • ContinuousLinearMap.fst ℝ ℝ ℝ + R.uη • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (R.vξ • ContinuousLinearMap.fst ℝ ℝ ℝ + R.vη • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem actual_loaded_chart_determinant (R : LoadedChartJet) :
    R.differential.det=R.Jac := by
  have E : R.differential.toLinearMap=Matrix.toLin (Basis.finTwoProd ℝ)
      (Basis.finTwoProd ℝ) !![R.uξ,R.uη;R.vξ,R.vη] := by
    apply LinearMap.ext
    intro x
    simp [LoadedChartJet.differential]
  change LinearMap.det R.differential.toLinearMap=R.Jac
  rw [E,LinearMap.det_toLin,Matrix.det_fin_two]
  rfl

theorem actual_loaded_direction_ratios (R : LoadedChartJet) :
    R.vξ=R.point.p^2*R.uξ ∧ R.uη=R.point.q^2*R.vη := by
  have M := R.m_pos
  have S : Real.sqrt (2*R.m)^2=2*R.m := Real.sq_sqrt (by positivity)
  have K : 0<Real.sqrt (2*R.m) := Real.sqrt_pos.2 (by positivity)
  constructor
  · unfold LoadedChartJet.point
    field_simp [K.ne',R.uξ_pos.ne']
    rw [S]
    nlinarith [R.nullξ]
  · unfold LoadedChartJet.point
    field_simp [K.ne',R.vη_pos.ne']
    rw [S]
    nlinarith [R.nullη]

/-- Inverting the actual coordinate differential in the two null directions
recovers the printed axial Y components, not merely their determinant. -/
theorem actual_loaded_axial_displacement (R : LoadedChartJet) (U V : ℝ)
    (E : U*R.uξ+V*R.vξ=R.fξ) (F : U*R.uη+V*R.vη=R.gη) :
    U=R.point.Yu ∧ V=R.point.Yv := by
  obtain ⟨S,T⟩ := actual_loaded_direction_ratios R
  have M := R.m_pos
  have K : 0<Real.sqrt (2*R.m) := Real.sqrt_pos.2 (by positivity)
  have A : R.fξ=Real.sqrt (2*R.m)*R.uξ*R.point.p := by
    unfold LoadedChartJet.point
    field_simp [K.ne',R.uξ_pos.ne']
  have B : R.gη=Real.sqrt (2*R.m)*R.vη*R.point.q := by
    unfold LoadedChartJet.point
    field_simp [K.ne',R.vη_pos.ne']
  let p := R.point.p
  let q := R.point.q
  let m := Real.sqrt (2*R.m)
  have E' : U+p^2*V=m*p := by
    rw [S,A] at E
    apply mul_right_cancel₀ R.uξ_pos.ne'
    change (U+R.point.p^2*V)*R.uξ=(Real.sqrt (2*R.m)*R.point.p)*R.uξ
    linear_combination E
  have F' : q^2*U+V=m*q := by
    rw [T,B] at F
    apply mul_right_cancel₀ R.vη_pos.ne'
    change (R.point.q^2*U+V)*R.vη=(Real.sqrt (2*R.m)*R.point.q)*R.vη
    linear_combination F
  have Q := R.point.denoms
  have D : 1-p^2*q^2≠0 := Q.2.2.ne'
  have L : 0<1+p*q := Q.1
  have U0 : U*(1-p^2*q^2)=m*p*(1-p*q) := by
    linear_combination E'-p^2*F'
  have V0 : V*(1-p^2*q^2)=m*q*(1-p*q) := by
    linear_combination F'-q^2*E'
  have E0 : U=m*p/(1+p*q) := by
    calc
      _ = U*(1-p^2*q^2)/(1-p^2*q^2) := by field_simp [D]
      _ = m*p*(1-p*q)/(1-p^2*q^2) := by rw [U0]
      _ = _ := (div_eq_div_iff D L.ne').2 (by ring)
  have F0 : V=m*q/(1+p*q) := by
    calc
      _ = V*(1-p^2*q^2)/(1-p^2*q^2) := by field_simp [D]
      _ = m*q*(1-p*q)/(1-p^2*q^2) := by rw [V0]
      _ = _ := (div_eq_div_iff D L.ne').2 (by ring)
  exact ⟨E0,F0⟩

theorem actual_loaded_flux_point (R : LoadedChartJet) :
    (R.point.Juv/2)*R.Jac=R.N*R.a*(R.uη/R.uξ) ∧
    (R.point.Juv/2)*R.Jac=R.N*R.b*(R.vξ/R.vη) := by
  obtain ⟨A,B,E,_⟩ := loaded_axes_constraints_and_jacobian R
  obtain ⟨P,Q⟩ := actual_loaded_direction_ratios R
  have H : R.point.D≠0 := R.point.denoms.2.2.ne'
  have G : (R.point.Juv/2)*R.Jac=R.N*R.m*R.vξ*R.uη := by
    rw [E]
    unfold MatterPoint.Juv
    change (2*R.N*R.m/R.point.D*(R.point.p^2*R.point.q^2))/2*
      (R.uξ*R.vη*R.point.D)=R.N*R.m*R.vξ*R.uη
    rw [P,Q]
    field_simp [H]
  constructor
  · rw [G]
    nth_rw 1 [A]
    field_simp [R.m_pos.ne',R.uξ_pos.ne']
  · rw [G]
    nth_rw 1 [B]
    field_simp [R.m_pos.ne',R.vη_pos.ne']

/-- Genuine 2D change of variables on the actual injective regular chart.
Unweighted integrals are over the actual chart image rather than an
invented rectangular overlap in the target labels. -/
theorem actual_loaded_flux_change_variables
    (Ω : Set (ℝ×ℝ)) (f : (ℝ×ℝ)→ℝ×ℝ) (J : (ℝ×ℝ)→ℝ)
    (T : (ℝ×ℝ)→LoadedChartJet) (N : ℝ)
    (S : MeasurableSet Ω) (I : InjOn f Ω)
    (D : ∀ x∈Ω, HasFDerivWithinAt f (T x).differential Ω x)
    (G : ∀ x∈Ω,J (f x)=(T x).point.Juv)
    (M : ∀ x∈Ω,(T x).N=N) :
    (∫ x in f '' Ω,J x/2) =
      N*(∫ x in Ω,(T x).a*((T x).uη/(T x).uξ)) ∧
    (∫ x in f '' Ω,J x/2) =
      N*(∫ x in Ω,(T x).b*((T x).vξ/(T x).vη)) := by
  let _ : (volume : Measure (ℝ×ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have E := integral_image_eq_integral_abs_det_fderiv_smul volume S D I (fun x=>J x/2)
  constructor
  · rw [E,←integral_const_mul]
    apply setIntegral_congr_fun S
    intro x X
    have P := (loaded_axes_constraints_and_jacobian (T x)).2.2.2
    change |(T x).differential.det| • (J (f x)/2)=N*((T x).a*((T x).uη/(T x).uξ))
    rw [actual_loaded_chart_determinant,abs_of_pos P,smul_eq_mul,G x X]
    simpa only [M x X,mul_assoc] using
      (mul_comm (T x).Jac ((T x).point.Juv/2)).trans (actual_loaded_flux_point (T x)).1
  · rw [E,←integral_const_mul]
    apply setIntegral_congr_fun S
    intro x X
    have P := (loaded_axes_constraints_and_jacobian (T x)).2.2.2
    change |(T x).differential.det| • (J (f x)/2)=N*((T x).b*((T x).vξ/(T x).vη))
    rw [actual_loaded_chart_determinant,abs_of_pos P,smul_eq_mul,G x X]
    simpa only [M x X,mul_assoc] using
      (mul_comm (T x).Jac ((T x).point.Juv/2)).trans (actual_loaded_flux_point (T x)).2

#print axioms actual_loaded_chart_determinant
#print axioms actual_loaded_axial_displacement
#print axioms actual_loaded_flux_point
#print axioms actual_loaded_flux_change_variables
end
end SAQG.Sections.Gravity.Collision
