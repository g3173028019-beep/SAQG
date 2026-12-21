import Causal.Section12TruncatedFresnel
import Causal.MovingCut
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! The half-line Abel diagnostic in the measured squared-length variable and
with the original negative pole Hessian, retaining the real Jacobian in BOTH
integrals. -/
namespace SAQG.Causal.Section12
open Complex MeasureTheory Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 480000
def rawPoleGaussian (S : StepGeometry ℝ) (h ε u : ℝ) : ℂ :=
  cexp (-((ε:ℂ)+I)*((|S.Huu|/(2*h):ℝ):ℂ)*(u:ℂ)^2)
def rawPoleRatio (S : StepGeometry ℝ) (h ε : ℝ) :=
  (∫ u in Ioi (-(S.D^2)), rawPoleGaussian S h ε u)/(∫ u : ℝ,rawPoleGaussian S h ε u)

theorem actual_pole_distance (S : StepGeometry ℝ) (h : ℝ) (H : 0<h) :
    √(|S.Huu|/(2*h))*S.D^2=√(S.D/(2*S.criticalD h)) := by
  have hU:=abs_pos.mpr S.Huu_neg.ne
  have sd:=S.D_pos;have sc:=S.charge_pos;have sv:=S.volume_pos;have sa:=sq_pos_of_pos S.sqrtA_pos
  have sx:=S.x_pos;have sy:=S.x_pos.trans S.ordered;have sH:=S.H_pos
  have C : 0<S.criticalD h := by unfold StepGeometry.criticalD StepGeometry.a;positivity
  have F:=S.fresnel_squared h
  have Q:=Real.sq_sqrt (show 0≤|S.Huu|/(2*h) by positivity)
  have P:=Real.sq_sqrt (show 0≤S.D/(2*S.criticalD h) by positivity)
  have X : |S.Huu|/(2*h)*S.D^4 = S.D/(2*S.criticalD h) := by
    field_simp [hU.ne',H.ne',sd.ne',C.ne'] at F ⊢
    nlinarith only [F]
  have Z : (√(|S.Huu|/(2*h))*S.D^2)^2=(√(S.D/(2*S.criticalD h)))^2 := by
    rw [mul_pow,Q,P];convert X using 1 <;> ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp Z

theorem measured_truncated_gaussian (S : StepGeometry ℝ) (h : ℝ) (H : 0<h) :
    Tendsto (rawPoleRatio S h) (𝓝[>] 0) (𝓝 ((1+erfAlong (quarterTurn*√(S.D/(2*S.criticalD h))))/2)) := by
  let k:=√(|S.Huu|/(2*h))
  have U:=abs_pos.mpr S.Huu_neg.ne
  have K : 0<k := Real.sqrt_pos.mpr (by positivity)
  have r (ε u : ℝ) : rawPoleGaussian S h ε u=abelGauss ε (k*u) := by
    unfold rawPoleGaussian abelGauss
    push_cast
    congr 1
    have t : (k:ℂ)^2=((|S.Huu|/(2*h):ℝ):ℂ) := by exact_mod_cast (Real.sq_sqrt (show 0≤|S.Huu|/(2*h) by positivity))
    rw [mul_pow,t];push_cast;ring
  have E (ε : ℝ) : rawPoleRatio S h ε=truncRatio ε (√(S.D/(2*S.criticalD h))) := by
    unfold rawPoleRatio truncRatio;simp_rw [r]
    rw [integral_comp_mul_left_Ioi (abelGauss ε) _ K,Measure.integral_comp_mul_left (abelGauss ε) k,
      mul_neg,show k*S.D^2=√(S.D/(2*S.criticalD h)) from actual_pole_distance S h H,abs_of_pos (inv_pos.mpr K)]
    simp only [Complex.real_smul]
    exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero K.ne'))
  rw [funext E]
  exact truncated_abel_exact _
#print axioms actual_pole_distance
#print axioms measured_truncated_gaussian
end
end SAQG.Causal.Section12
