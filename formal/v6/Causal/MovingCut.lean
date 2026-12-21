import Causal.Response

/-! §12.6 short-step diagnostics and §12.5 lateral-cut obstruction. -/
namespace SAQG.Causal
open MeasureTheory Set
noncomputable section
namespace StepGeometry

def criticalD (S : StepGeometry ℝ) (ħ : ℝ) : ℝ :=
  4*ħ*S.volume/(9*S.charge*S.a*S.x*S.y*S.H)

theorem fresnel_squared (S : StepGeometry ℝ) (ħ : ℝ) :
    ħ / |S.Huu| / (S.D^4) = S.criticalD ħ / S.D := by
  have hs : S.D ≠ 0 := S.D_pos.ne'
  have hc : S.charge ≠ 0 := S.charge_pos.ne'
  have ha : S.a ≠ 0 := pow_ne_zero _ S.sqrtA_pos.ne'
  have hv : S.volume ≠ 0 := S.volume_pos.ne'
  have hh : S.H ≠ 0 := S.H_pos.ne'
  have hx : S.x ≠ 0 := S.x_pos.ne'
  have hy : S.y ≠ 0 := (S.x_pos.trans S.ordered).ne'
  rw [abs_of_neg S.Huu_neg]
  unfold Huu criticalD
  field_simp

/-- Exact stationary pole stroke for the physical coordinate section that
places the entrance at U and exit at V, not an oscillatory width. -/
theorem stationary_pole_closed (S : StepGeometry ℝ) (Qx Qy : ℝ) :
    S.stationaryPole (S.x*Qx) (S.y*Qy) =
      S.D*S.L/(2*S.sqrtA*S.H)*(Qy-Qx) := by
  have hs : S.D ≠ 0 := S.D_pos.ne'
  have hc : S.charge ≠ 0 := S.charge_pos.ne'
  have hsa : S.sqrtA ≠ 0 := S.sqrtA_pos.ne'
  have hv : S.volume ≠ 0 := S.volume_pos.ne'
  have hh : S.H ≠ 0 := S.H_pos.ne'
  have hx : S.x ≠ 0 := S.x_pos.ne'
  have hy : S.y ≠ 0 := (S.x_pos.trans S.ordered).ne'
  unfold stationaryPole Huu HuU HuV StepGeometry.a
  field_simp
  ring

theorem raw_stroke_per_momentum (S : StepGeometry ℝ) (P : ℝ) :
    (S.D*S.L/(2*S.sqrtA*S.H)*(S.tau*P)) / S.D^2 =
      (8*S.volume/(9*S.charge*S.sqrtA*S.x*S.y*S.L))*P := by
  have hs : S.D ≠ 0 := S.D_pos.ne'
  have hc : S.charge ≠ 0 := S.charge_pos.ne'
  have hsa : S.sqrtA ≠ 0 := S.sqrtA_pos.ne'
  have hv : S.volume ≠ 0 := S.volume_pos.ne'
  have hh : S.H ≠ 0 := S.H_pos.ne'
  have hx : S.x ≠ 0 := S.x_pos.ne'
  have hy : S.y ≠ 0 := (S.x_pos.trans S.ordered).ne'
  have hL : S.L ≠ 0 := S.L_pos.ne'
  rw [S.tau_closed]
  field_simp
  ring

end StepGeometry

/-- Limiting equal-Gram model used in the lateral response argument. The
branch parameter h is strictly between −1 and 1. -/
def tiltedEqualGram (p rr h : ℝ) : ℝ :=
  (2*rr+( (1+h)^2*rr/(1-h)+(1-h)^2*rr/(1+h) )/2) /
  (p^2 * (rr+h*rr/(1-h)) * (rr-h*rr/(1+h)))

theorem tilted_equalLimit (p rr h : ℝ) (hp : p≠0) (hr : rr≠0)
    (hlo : -1<h) (hhi : h<1) :
    tiltedEqualGram p rr h = (3+h^2)/(p^2*rr) := by
  have hh1 : 1-h ≠ 0 := by linarith
  have hh2 : 1+h ≠ 0 := by linarith
  have h1 : rr+h*rr/(1-h)=rr/(1-h) := by field_simp; ring
  have h2 : rr-h*rr/(1+h)=rr/(1+h) := by field_simp; ring
  unfold tiltedEqualGram
  rw [h1,h2]
  field_simp
  ring

/-- The limiting directional second difference is strictly positive for
opposite nonzero slopes. Here rr=R²; hence the coefficient 2/R⁴. -/
theorem limiting_lateral_defect (p rr b : ℝ) (hp : 0<p) (hr : 0<rr)
    (hb : b≠0) (adm : |p*b/Real.sqrt rr|<1) :
    tiltedEqualGram p rr (-p*b/Real.sqrt rr) +
    tiltedEqualGram p rr (p*b/Real.sqrt rr) - 2*tiltedEqualGram p rr 0 = 2*b^2/rr^2 ∧
    0 < 2*b^2/rr^2 := by
  have h := abs_lt.mp adm
  have hsqrt : (Real.sqrt rr)^2=rr := Real.sq_sqrt hr.le
  have hn : Real.sqrt rr ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have he : -(p*b/Real.sqrt rr) = -p*b/Real.sqrt rr := by ring
  rw [← he]
  rw [tilted_equalLimit _ _ _ hp.ne' hr.ne' (by linarith [h.2]) (by linarith [h.1]),
      tilted_equalLimit _ _ _ hp.ne' hr.ne' h.1 h.2,
      tilted_equalLimit _ _ 0 hp.ne' hr.ne' (by norm_num) (by norm_num)]
  constructor
  · field_simp
    ring_nf
    rw [hsqrt]
  · positivity

/-- Packet test: positive endpoints satisfying the stated Robertson product
bound cannot both be below the claimed optimum. The algebra does not
assert an uncertainty relation in an unconstructed operator domain. -/
theorem packet_endpoint_minimum (ħ T σx σy : ℝ) (_hħ : 0<ħ) (_hT : 0<T)
    (hx : 0≤σx) (hy : 0≤σy) (robertson : ħ*T/2 ≤ σx*σy) :
    Real.sqrt (ħ*T/2) ≤ max σx σy := by
  have hn : 0≤max σx σy := hx.trans (le_max_left _ _)
  apply (Real.sqrt_le_iff).2
  exact ⟨hn, robertson.trans (by
    rw [pow_two]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hy hn)⟩

theorem zero_covariance_packet (ħ T t : ℝ) (hħ : 0<ħ) (hT : 0<T) (h₁ : 0≤t) (h₂ : t≤T) :
    ħ*T/4+(t-T/2)^2*(ħ/T) ≤ ħ*T/2 := by
  have h := mul_nonneg h₁ (sub_nonneg.mpr h₂)
  have hsq : (t-T/2)^2 ≤ T^2/4 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hsq (div_nonneg hħ.le hT.le)
  have e : T^2/4*(ħ/T)=ħ*T/4 := by
    field_simp
  linarith

#print axioms StepGeometry.fresnel_squared
#print axioms StepGeometry.stationary_pole_closed
#print axioms StepGeometry.raw_stroke_per_momentum
#print axioms limiting_lateral_defect
#print axioms packet_endpoint_minimum
#print axioms zero_covariance_packet
end
end SAQG.Causal
