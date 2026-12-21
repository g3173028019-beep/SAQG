import Gravity.CollisionScalarCurvature
import Gravity.CollisionRectangle

/-! Auxiliary original §28 checks: stationary focusing linearization, quiet
reference balance, and the actual held topological curvature term. -/
namespace SAQG.Sections.Gravity.Collision
open Set MeasureTheory
open scoped Interval
noncomputable section

theorem actual_stationary_focus_linearization
    (T Xp rK Q : ℝ→ℝ) (F T' J K L : ℝ)
    (F0 : 0<F) (XE : Xp 0=F) (TE : T 0=0) (RE : rK 0=0)
    (HT : HasDerivAt T T' 0) (HX : HasDerivAt Xp J 0)
    (HR : HasDerivAt rK K 0) (HQ : HasDerivAt Q L 0) :
    HasDerivAt (fun e=>T e/(2*Xp e)+Q e*(rK e)^2) (T'/(2*F)) 0 := by
  have A := HT.div (HX.const_mul 2) (by rw [XE]; positivity)
  have B := HQ.mul (HR.pow 2)
  have C := A.add B
  change HasDerivAt (fun e=>T e/(2*Xp e)+Q e*(rK e)^2) _ 0 at C
  convert C using 1
  norm_num [Pi.pow_apply,XE,TE,RE]
  field_simp [F0.ne']

theorem actual_initially_parallel_first_kick (θ T : ℝ→ℝ) (a b F : ℝ)
    (TH : θ a=0)
    (D : ∀ t∈[[a,b]],HasDerivAt θ (-(T t/(2*F))) t)
    (I : IntervalIntegrable T volume a b) :
    θ b= -(∫ t in a..b,T t)/(2*F) := by
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt D (I.div_const (2*F)).neg
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_div,TH,sub_zero] at E
  rw [←E,neg_div]

/-- The actual quiet reference has flat h, stationary r, and zero
excess Hilbert stress. These independent equations fix U and U'. -/
theorem actual_quiet_reference_conditions (m U Up : ℝ) (M : 0<m)
    (h_eq : 0+m*U/2=0) (area_eq : 0-0-0+Up=0) : U=0 ∧ Up=0 := by
  constructor
  · exact (mul_eq_zero.mp (by linarith : m*U=0)).resolve_left M.ne'
  · linarith

theorem actual_reference_character_drops_out (X : ℝ→ℝ) (p c ℓ : ℝ)
    (D : HasDerivAt X p 1) :
    HasDerivAt (fun r=>X r+c+ℓ*r) (p+ℓ) 1 := by
  have H := (D.add_const c).add ((hasDerivAt_id (1:ℝ)).const_mul ℓ)
  change HasDerivAt (fun r=>X r+c+ℓ*r) _ 1 at H
  simpa only [mul_one] using H

/-- At fixed x the two-dimensional curvature density is a true mixed
divergence on the loaded conformal chart; the integrated work is an edge
pairing. Holding x and fixing those boundary readings is essential. -/
theorem actual_held_topological_curvature (R : CutRectangle) (B : ℝ)
    (σ σu σuv : ℝ→ℝ→ℝ) (J : MixedJet R σ σu σuv) :
    R.integrate (fun u v=>4*B*σuv u v)=4*B*R.corner σ := by
  unfold CutRectangle.integrate
  simp only [intervalIntegral.integral_const_mul]
  have E := actual_rectangle_mixed_ftc R σ σu σuv J
  exact congrArg (fun z=>4*B*z) E

theorem actual_held_topological_no_bulk_change (R : CutRectangle) (B : ℝ)
    (σ τ σu τu σuv τuv : ℝ→ℝ→ℝ)
    (HS : MixedJet R σ σu σuv) (HT : MixedJet R τ τu τuv)
    (A : σ R.u1 R.v1=τ R.u1 R.v1) (C : SameIncoming R σ τ) :
    R.integrate (fun u v=>4*B*σuv u v)=R.integrate (fun u v=>4*B*τuv u v) := by
  have H := actual_same_incoming_corner_difference R σ τ C
  rw [A,sub_self] at H
  rw [actual_held_topological_curvature R B σ σu σuv HS,
    actual_held_topological_curvature R B τ τu τuv HT,sub_eq_zero.mp H]

theorem actual_axial_null_coordinate_scale (t z : ℝ) :
    -2*((t-z)/Real.sqrt 2)*((t+z)/Real.sqrt 2)= -t^2+z^2 := by
  have H : Real.sqrt (2:ℝ)^2=2 := Real.sq_sqrt (by norm_num)
  have P : (Real.sqrt (2:ℝ))≠0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp [P]
  nlinarith [congrArg (fun x : ℝ=>x*(-t^2+z^2)) H]

/-- A restricted deformation annihilating the uu variation determines no
candidate residual in that stress component, even if every allowed test
annihilates the action. This is not a failure of the independent metric law. -/
theorem actual_missing_null_variation_blind (m : ℝ) (M : 0<m) :
    (∀ a _b _c : ℝ,a=0→m*a=0) ∧ m*(1:ℝ)≠0 := by
  exact ⟨by intro a b c H; rw [H,mul_zero],by simpa using M.ne'⟩

/-- Distinct free χ coefficients give the same stationary null focus
for the same X'=F and physical J. No χ=1 relation is imposed here. -/
theorem actual_focus_does_not_fix_clock (F χ J rpp : ℝ) (P : 0<F)
    (E : -(F*rpp)=J/2) : -rpp=J/(2*F) ∧ 2*(χ*F/2)/F=χ := by
  refine ⟨?_,?_⟩
  · apply (eq_div_iff (by positivity : 2*F≠0)).2
    linarith
  · field_simp [P.ne']

/-- The coefficient written r X''/X' is literally the derivative of log X'
in logarithmic area, in any regular positive area and charge branch. -/
theorem actual_log_charge_wake_slope (Xp : ℝ→ℝ) (r Xpp : ℝ) (R : 0<r)
    (P : 0<Xp r) (D : HasDerivAt Xp Xpp r) :
    HasDerivAt (fun y=>Real.log (Xp (Real.exp y))) (r*Xpp/Xp r) (Real.log r) := by
  have E := D.comp_of_eq (Real.log r) (Real.hasDerivAt_exp (Real.log r))
    (Real.exp_log R).symm
  have H := E.log (by simpa only [Function.comp_apply,Real.exp_log R] using P.ne')
  change HasDerivAt (fun y=>Real.log (Xp (Real.exp y))) _ (Real.log r) at H
  simpa only [Function.comp_apply,Real.exp_log R,mul_comm] using H

/-- A radius-dependent Weyl change is not invisible to the clocks coupled
to the physical metric. The same incoming label is retained. -/
theorem actual_weyl_changes_matter_clock (σ r : ℝ→ℝ→ℝ) (φ : ℝ→ℝ) (u v : ℝ) :
    beaconRate (fun u v=>σ u v+φ (r u v)) u v=
      Real.exp (2*φ (r u v))*beaconRate σ u v := by
  unfold beaconRate
  rw [show 2*(σ u v+φ (r u v))=2*φ (r u v)+2*σ u v by ring,Real.exp_add]

/-- The X-weighted curvature divergence under a Weyl change contributes
2 X' φ' (∇r)^2 after transferring the exact divergence to the edge.
This is a change of coefficient and of physical metric, not gauge fixing. -/
theorem actual_weyl_kinetic_shift (X Xp φp boxφ grad_r_sq : ℝ) :
    -(2*X*boxφ)=-2*(X*boxφ+Xp*φp*grad_r_sq)+2*Xp*φp*grad_r_sq := by ring

/-- Normal-frame connection has signed components -σ_u and σ_v.
For this orientation the true orbit scalar density is twice its curl.
This is the geometric factor in the oriented smoothing calculation. -/
theorem actual_normal_frame_curvature_twice_curl (P : OrbitSecondPoint) :
    P.toOrbitPoint.m*(∑ i : Fin 2,∑ j : Fin 2,P.toOrbitPoint.inverse i j*P.ricci i j)=
      2*(P.σuv-(-P.σuv)) := by
  rw [actual_double_null_scalar]
  have N : P.toOrbitPoint.m≠0 := (Real.exp_pos _).ne'
  field_simp [N]
  ring

#print axioms actual_stationary_focus_linearization
#print axioms actual_initially_parallel_first_kick
#print axioms actual_quiet_reference_conditions
#print axioms actual_reference_character_drops_out
#print axioms actual_held_topological_curvature
#print axioms actual_held_topological_no_bulk_change
#print axioms actual_weyl_changes_matter_clock
#print axioms actual_weyl_kinetic_shift
#print axioms actual_normal_frame_curvature_twice_curl
#print axioms actual_focus_does_not_fix_clock
#print axioms actual_log_charge_wake_slope
#print axioms actual_axial_null_coordinate_scale
#print axioms actual_missing_null_variation_blind
end
end SAQG.Sections.Gravity.Collision
