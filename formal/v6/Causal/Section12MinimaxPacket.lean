import Causal.Section12GaussianPacket
import Causal.Section12Robertson
/-! Exact momentum readout and symmetrized covariance of the optimal
midpoint packet; worst endpoint RMS for every normalized Schwartz state. -/
namespace SAQG.Causal.Section12
open Complex MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
set_option maxHeartbeats 500000
theorem best_packet_P (h T : ℝ) (H : 0<h) (S : 0<T) :
    let v:=bestVar h T H S
    (∫ k : ℝ, (star (packet v k)*pOp h (packet v) k).re)=0 ∧
    (∫ k : ℝ, ‖pOp h (packet v) k‖^2)=h/T := by
  let v:=bestVar h T H S
  have V : v≠0 := by
    have n : 0<(v:ℝ) := by change 0<1/(4*Real.pi^2*h*T);positivity
    exact_mod_cast n.ne'
  have K (k : ℝ) : pOp h (packet v) k=((2*Real.pi*h:ℝ):ℂ)*(k:ℂ)*packet v k := by unfold pOp;push_cast;ring
  change (∫ k : ℝ, (star (packet v k)*pOp h (packet v) k).re)=0 ∧ (∫ k : ℝ, ‖pOp h (packet v) k‖^2)=h/T
  simp_rw [K]
  have ⟨a,b⟩:=packet_quadratic_read v V ((2*Real.pi*h:ℝ):ℂ)
  refine ⟨a,b.trans ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  change (2*Real.pi*h)^2*(1/(4*Real.pi^2*h*T))=h/T
  field_simp [Real.pi_ne_zero,H.ne',S.ne'];ring

theorem midpoint_covariance_zero (h : ℝ) (H : h≠0) (v : ℝ≥0) :
    (∫ k : ℝ, (star (xAfter h 0 (packet v) k)*pOp h (packet v) k).re)=0 := by
  have Z (k : ℝ) : (star (xAfter h 0 (packet v) k)*pOp h (packet v) k).re=0 := by
    rw [packet_position _ _ H]
    simp [packetCoeff,packet,pOp,Complex.star_def,Complex.mul_re,Complex.mul_im]
  simp_rw [Z];simp

theorem arbitrary_endpoint_max (h T a b : ℝ) (H : 0<h) (S : 0<T) (f : Test) (F : ‖incl f‖=1) :
    Real.sqrt (h*T/2) ≤ max ‖incl (SX f)-(a:ℂ)•incl f‖ ‖incl (SY h T f)-(b:ℂ)•incl f‖ := by
  let x:=‖incl (SX f)-(a:ℂ)•incl f‖;let y:=‖incl (SY h T f)-(b:ℂ)•incl f‖
  have P : h*T/2≤x*y := packet_endpoint_uncertainty h T a b H S f F
  have N : 0≤max x y := (norm_nonneg _).trans (le_max_left x y)
  apply (Real.sqrt_le_iff.mpr ⟨N,?_⟩)
  rw [pow_two]
  exact P.trans (mul_le_mul (le_max_left x y) (le_max_right x y) (norm_nonneg _) N)

theorem strict_interior_optimum (h T t : ℝ) (H : 0<h) (S : 0<T) (L : 0<t) (R : t<T) :
    let v:=bestVar h T H S
    (∫ k : ℝ, ‖xAfter h (t-T/2) (packet v) k‖^2)<h*T/2 := by
  dsimp only;rw [best_packet_width]
  have N : 0<h/T*t*(T-t) := by positivity
  have E : h*T/2-(h*T/4+(t-T/2)^2*(h/T))=(h/T)*t*(T-t) := by field_simp [S.ne'];ring
  linarith
#print axioms best_packet_P
#print axioms midpoint_covariance_zero
#print axioms arbitrary_endpoint_max
#print axioms strict_interior_optimum
end
end SAQG.Causal.Section12
