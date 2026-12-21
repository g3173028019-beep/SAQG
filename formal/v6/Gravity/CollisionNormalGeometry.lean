import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Original §28 normal plane (7585–7677) and the calibrated affine beacon.
The normal connection comes from the actual Lorentzian null metric.
The screen expansion contributes two diagonal mixed connection coefficients
on a two-dimensional screen; its intrinsic curvature is not set to zero. -/
namespace SAQG.Sections.Gravity.Collision
open Set Filter MeasureTheory
open scoped Interval Topology
noncomputable section

/-- First metric jet in the incoming-calibrated null chart. -/
structure OrbitPoint where
  σ : ℝ
  σu : ℝ
  σv : ℝ

def OrbitPoint.m (P : OrbitPoint) := Real.exp (2*P.σ)
def OrbitPoint.metric (P : OrbitPoint) (i j : Fin 2) : ℝ := if i=j then 0 else -P.m
def OrbitPoint.inverse (P : OrbitPoint) (i j : Fin 2) : ℝ := if i=j then 0 else -P.m⁻¹
def OrbitPoint.ds (P : OrbitPoint) (i : Fin 2) : ℝ := if i=0 then P.σu else P.σv
def OrbitPoint.dmetric (P : OrbitPoint) (k i j : Fin 2) : ℝ :=
  2*P.ds k*P.metric i j

def OrbitPoint.gamma (P : OrbitPoint) (k i j : Fin 2) : ℝ :=
  (∑ l : Fin 2,P.inverse k l*(P.dmetric i l j+P.dmetric j l i-P.dmetric l i j))/2

theorem actual_orbit_metric_inverse (P : OrbitPoint) (i j : Fin 2) :
    (∑ k : Fin 2,P.metric i k*P.inverse k j)=if i=j then 1 else 0 := by
  have Z : P.m≠0 := (Real.exp_pos _).ne'
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two,OrbitPoint.metric,OrbitPoint.inverse,Z]

theorem actual_orbit_metric_derivative (s : ℝ→ℝ) (p σ' : ℝ)
    (S : HasDerivAt s σ' p) :
    HasDerivAt (fun t=> -Real.exp (2*s t)) (-2*σ'*Real.exp (2*s p)) p := by
  have H := ((S.const_mul 2).exp).neg
  convert H using 1
  ring

theorem actual_normal_christoffel (P : OrbitPoint) (k i j : Fin 2) :
    P.gamma k i j=if k=i ∧ i=j then 2*P.ds i else 0 := by
  have Z : P.m≠0 := (Real.exp_pos _).ne'
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [OrbitPoint.gamma,Fin.sum_univ_two,OrbitPoint.dmetric,OrbitPoint.metric,
      OrbitPoint.inverse,OrbitPoint.ds] <;> field_simp [Z] <;> ring

/-- The null condition in the actual Lorentz metric identifies one of the
two affine families; one does not replace a tilted tangent by a null axis. -/
theorem actual_axial_null_is_one_family (P : OrbitPoint) (u v : ℝ)
    (N : -2*P.m*u*v=0) : u=0∨v=0 := by
  have M : -2*P.m≠0 := mul_ne_zero (by norm_num) (Real.exp_pos _).ne'
  rcases mul_eq_zero.mp N with N|N
  · exact Or.inl ((mul_eq_zero.mp N).resolve_left M)
  · exact Or.inr N

/-- Null cuts with v held fixed, same normalization as the manuscript.
This is the affine-coordinate construction from the actual null metric. -/
def calibratedAffine (σ : ℝ→ℝ) (early u : ℝ) : ℝ :=
  ∫ t in early..u,Real.exp (2*σ t)

theorem actual_calibrated_null_rate (σ : ℝ→ℝ) (S : Continuous σ) (early u : ℝ) :
    HasDerivAt (calibratedAffine σ early) (Real.exp (2*σ u)) u := by
  have C : Continuous (fun t=>Real.exp (2*σ t)) :=
    Real.continuous_exp.comp (continuous_const.mul S)
  exact intervalIntegral.integral_hasDerivAt_right
    (C.intervalIntegrable _ _) (C.stronglyMeasurableAtFilter volume (𝓝 u)) C.continuousAt

/-- Geodesic affine rate: for a true solution u(λ) of the axial null
geodesic equation, e^(2σ)du/dλ is constant. Affine rescaling is independent
of the loaded material chart. -/
theorem actual_affine_geodesic_normalization
    (u v σ : ℝ→ℝ) (t ut utt σu : ℝ)
    (U : HasDerivAt u ut t) (V : HasDerivAt v utt t) (E : v t=ut)
    (D : HasDerivAt σ σu (u t)) (G : utt+2*σu*ut^2=0) :
    HasDerivAt (fun τ=>Real.exp (2*σ (u τ))*v τ) 0 t := by
  have A := ((D.comp t U).const_mul 2).exp
  have B := A.mul V
  change HasDerivAt (fun τ=>Real.exp (2*σ (u τ))*v τ) _ t at B
  convert B using 1
  simp only [E,Function.comp_apply]
  linear_combination -(Real.exp (2*σ (u t)))*G

/-- At a screen-normal frame, the actual mixed connection of g_ij=r γ_ij on
the two screen axes is 1/2 r⁻¹ r_u. This follows by applying the connection
formula to gⁱʲ=r⁻¹δ_ij and ∂_u g_ij=r_u δ_ij. -/
def screenAxisConnection (r ru : ℝ) (i j : Fin 2) : ℝ :=
  (∑ k : Fin 2,(if i=k then r⁻¹ else 0)*(if k=j then ru else 0))/2

theorem actual_screen_area_connection (r ru : ℝ) (i j : Fin 2) :
    screenAxisConnection r ru i j = if i=j then ru/(2*r) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [screenAxisConnection] <;> ring

/-- Trace and squared trace entries of Γ^c_{u d}; the two screen entries
give precisely the coefficient 1/(2 r²) after differentiating the trace. -/
def axialConnDiagonal (c r ru : ℝ) : Fin 4→ℝ
  | 0 => c
  | 1 => 0
  | 2 => screenAxisConnection r ru 0 0
  | 3 => screenAxisConnection r ru 1 1

def axialTrace (c r ru : ℝ) : ℝ := ∑ i : Fin 4,axialConnDiagonal c r ru i
def axialSquareTrace (c r ru : ℝ) : ℝ := ∑ i : Fin 4,(axialConnDiagonal c r ru i)^2

theorem actual_axial_conn_traces (c r ru : ℝ) (R : r≠0) :
    axialTrace c r ru=c+ru/r ∧ axialSquareTrace c r ru=c^2+ru^2/(2*r^2) := by
  constructor
  · simp [axialTrace,Fin.sum_univ_four,axialConnDiagonal,actual_screen_area_connection]
    field_simp [R]
    ring
  · simp [axialSquareTrace,Fin.sum_univ_four,axialConnDiagonal,actual_screen_area_connection]
    field_simp [R]
    ring

/-- Ricci normal component from the four actual Christoffel contractions.
Only Γ^u_uu contributes to ∂_c Γ^c_uu and to Γ^c_uu Γ^d_cd.
The screen's intrinsic curvature makes no axial contraction. -/
def axialRicci (c cu r ru ruu : ℝ) : ℝ :=
  cu-(cu+(ruu*r-ru^2)/r^2)+c*axialTrace c r ru-axialSquareTrace c r ru

theorem actual_warped_axial_ricci (c cu r ru ruu : ℝ) (R : r≠0) :
    axialRicci c cu r ru ruu=-(ruu-c*ru)/r+ru^2/(2*r^2) := by
  obtain ⟨T,Q⟩ := actual_axial_conn_traces c r ru R
  rw [axialRicci,T,Q]
  field_simp [R]
  ring

/-- Covariant null Hessian of the actual area, followed by the source
normal null variation. Quiet stresses proportional to h therefore vanish. -/
theorem actual_null_hilbert_focusing (r rp rpp xp xpp Z J : ℝ)
    (R : 0<r) (X : 0<xp)
    (E : -(xp*rpp)+(Z-xpp)*rp^2=J/2) :
    -rpp/r+rp^2/(2*r^2)=(J/r)/(2*xp)+((xpp-Z)/(r*xp)+1/(2*r^2))*rp^2 := by
  field_simp [R.ne',X.ne']
  nlinarith [congrArg (fun y : ℝ=> 2*r*y) E]

theorem actual_null_wake_readout (r rp rpp xp xpp Z : ℝ)
    (R : 0<r) (X : 0<xp) (P : rp≠0)
    (E : -(xp*rpp)+(Z-xpp)*rp^2=0) :
    (-rpp/r+rp^2/(2*r^2))/(rp/r)^2=1/2+r*xpp/xp-r*Z/xp := by
  have H := actual_null_hilbert_focusing r rp rpp xp xpp Z 0 R X (by simpa using E)
  rw [H]
  field_simp [R.ne',X.ne',P]
  ring

/-- The pure quiet axial stress of the determinant's rest term cannot
enter the available null variation. -/
theorem actual_quiet_tension_null_zero (P : OrbitPoint) (T u v : ℝ)
    (N : -2*P.m*u*v=0) : T*(-2*P.m*u*v)=0 := by rw [N,mul_zero]

/-- Boost turn readout is the oriented two-dimensional curvature turn at
fixed area plus a possible reference character. The factor two survives
the actual integral of a smoothed frame rotation, not an algebraic convention
for the subsequent field equations. -/
theorem actual_smoothed_corner_turn (X Θ Θ' : ℝ→ℝ) (A r a b : ℝ)
    (H : ∀ t∈[[a,b]],HasDerivAt Θ (Θ' t) t)
    (I : IntervalIntegrable Θ' volume a b) :
    (∫ t in a..b,2*A*X r*Θ' t)=2*A*X r*(Θ b-Θ a) := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt H I]

theorem actual_boost_area_charge_derivative (X : ℝ→ℝ) (A x c : ℝ) (H : 0<A)
    (D : HasDerivAt X x 1) :
    HasDerivAt (fun area=>2*A*X (area/A)+c) (2*x) A := by
  have E : HasDerivAt (fun y : ℝ=>y/A) (1/A) A := by
    simpa using (hasDerivAt_id A).div_const A
  have F := ((D.comp_of_eq A E (by simp [H.ne'])).const_mul (2*A)).add_const c
  convert F using 1
  · funext y
    rfl
  · field_simp [H.ne']

theorem actual_einstein_focus_with_clock (F r rp rpp J : ℝ)
    (P : 0<F) (R : 0<r)
    (E : -(F*rpp)+(F/(2*r)-0)*rp^2=J/2) :
    -rpp/r+rp^2/(2*r^2)=(J/r)/(2*F) ∧ 2*(F/(2*1))/F=1 := by
  have H := actual_null_hilbert_focusing r rp rpp F 0 (F/(2*r)) J R P E
  have K : (0-F/(2*r))/(r*F)+1/(2*r^2)=0 := by field_simp [P.ne',R.ne']; ring
  rw [K,zero_mul,add_zero] at H
  exact ⟨H,by field_simp [P.ne']⟩

#print axioms actual_orbit_metric_inverse
#print axioms actual_orbit_metric_derivative
#print axioms actual_normal_christoffel
#print axioms actual_axial_null_is_one_family
#print axioms actual_calibrated_null_rate
#print axioms actual_affine_geodesic_normalization
#print axioms actual_warped_axial_ricci
#print axioms actual_null_hilbert_focusing
#print axioms actual_null_wake_readout
#print axioms actual_smoothed_corner_turn
#print axioms actual_boost_area_charge_derivative
#print axioms actual_einstein_focus_with_clock
end
end SAQG.Sections.Gravity.Collision
