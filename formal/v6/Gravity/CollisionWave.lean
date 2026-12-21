import Gravity.CollisionMatter
import Gravity.CollisionRectangle
import Mathlib.Tactic

/-! Actual determinant displacement variation and its loaded conformal wave.
The independent clock still runs in the orbit metric, not this material metric. -/
namespace SAQG.Sections.Gravity.Collision
open Set MeasureTheory
open scoped Interval
noncomputable section

theorem actual_determinant_displacement_variation
    (N m u v a b : ℝ) (M : 0<m) (D : 0<1-2/m*u*v) :
    HasDerivAt (fun t:ℝ=> -N*m*(Real.sqrt (1-2/m*(u+t*a)*(v+t*b))-1))
      (N*(a*v+u*b)/Real.sqrt (1-2/m*u*v)) 0 := by
  let Q := fun t : ℝ=>1-2/m*((u+t*a)*(v+t*b))
  have A : HasDerivAt (fun t : ℝ=>u+t*a) a 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const a).const_add u)
  have B : HasDerivAt (fun t : ℝ=>v+t*b) b 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const b).const_add v)
  have T := (((A.mul B).const_mul (2/m)).const_sub 1)
  change HasDerivAt Q _ 0 at T
  have Q0 : Q 0=1-2/m*u*v := by simp [Q,mul_assoc]
  have S := ((T.sqrt (Q0 ▸ D).ne').sub_const 1).const_mul (-N*m)
  convert S using 1
  · funext t
    simp only [Q,mul_assoc]
  · rw [Q0]
    simp only [zero_mul,add_zero]
    field_simp [M.ne',(Real.sqrt_pos.2 D).ne']

/-- With Γ=h+dY², the inverse and the area density together give the
current varying the literal determinant. This checks both axial entries. -/
theorem actual_loaded_inverse_current
    (m u v : ℝ) (M : 0<m) (P : 0<1-2/m*u*v) :
    let D := -(m^2)+2*m*u*v
    let S := Real.sqrt (1-2/m*u*v)
    let vol := m*S
    vol*((v^2/D)*u+((m-u*v)/D)*v)= -v/S ∧
      vol*(((m-u*v)/D)*u+(u^2/D)*v)= -u/S := by
  intro D S vol
  have S0 : 0<S := Real.sqrt_pos.2 P
  have H : S^2=1-2/m*u*v := Real.sq_sqrt P.le
  have E : D= -(m*S)^2 := by
    dsimp only [D]
    rw [mul_pow,H]
    field_simp [M.ne']
    ring
  rw [E]
  constructor
  · calc
      _ = vol*(m*v/(-(m*S)^2)) := by congr 1; ring
      _ = _ := by
        dsimp only [vol]
        field_simp [M.ne',S0.ne']
  · calc
      _ = vol*(m*u/(-(m*S)^2)) := by congr 1; ring
      _ = _ := by
        dsimp only [vol]
        field_simp [M.ne',S0.ne']

/-- The current density in a true loaded conformal null chart (density
e^{2σ_loaded}=mL>0) has no remaining conformal factor. -/
theorem actual_loaded_null_current (mL u v : ℝ) (M : 0<mL) :
    mL*((0:ℝ)*u+(-mL⁻¹)*v)= -v ∧
    mL*((-mL⁻¹)*u+(0:ℝ)*v)= -u := by
  constructor <;> field_simp [M.ne'] <;> ring

/-- Its true divergence is the sum of the two mixed derivatives.
Consequently, equality of the mixed jets (C² displacement) reduces the
loaded determinant equation to the mixed wave equation. -/
theorem actual_loaded_wave_equation (Yξ Yη : ℝ→ℝ) (ξ η Yξη Yηξ : ℝ)
    (S : HasDerivAt Yξ Yξη η) (T : HasDerivAt Yη Yηξ ξ)
    (C : Yξη=Yηξ)
    (E : deriv (fun x=> -Yη x) ξ+deriv (fun y=> -Yξ y) η=0) :
    Yξη=0 := by
  change deriv (-Yη) ξ+deriv (-Yξ) η=0 at E
  rw [T.neg.deriv,S.neg.deriv,←C] at E
  linarith

theorem actual_loaded_wave_separation (R : CutRectangle) (Y Yξ : ℝ→ℝ→ℝ)
    (D : ∀ (ξ η : ℝ) (X : ξ∈Icc R.u0 R.u1) (V : η∈Icc R.v0 R.v1),
      MixedJet ⟨R.u0,ξ,R.v0,η,X.1,V.1⟩ Y Yξ (fun _ _=>0)) :
    ∀ ξ∈Icc R.u0 R.u1,∀ η∈Icc R.v0 R.v1,
      Y ξ η=Y ξ R.v0+(Y R.u0 η-Y R.u0 R.v0) := by
  intro ξ X η E
  let S : CutRectangle := ⟨R.u0,ξ,R.v0,η,X.1,E.1⟩
  have T := actual_rectangle_mixed_ftc S Y Yξ _ (D ξ η X E)
  simp only [CutRectangle.integrate,intervalIntegral.integral_zero,CutRectangle.corner,S] at T
  linarith

#print axioms actual_determinant_displacement_variation
#print axioms actual_loaded_inverse_current
#print axioms actual_loaded_null_current
#print axioms actual_loaded_wave_equation
#print axioms actual_loaded_wave_separation
end
end SAQG.Sections.Gravity.Collision
