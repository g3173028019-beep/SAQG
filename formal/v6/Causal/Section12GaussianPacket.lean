import Causal.Section12Heisenberg
import Causal.MovingCut
import Mathlib.Probability.Distributions.Gaussian.Real
/-! §12.7. Normalized analytic wavefunction in the **same** Fourier
coordinate as the reduced multiplier. Its exact real Gaussian density,
two moments, and Q/P action yield the endpoint widths without positing
a covariance or postulating a saturating packet. -/
namespace SAQG.Causal.Section12
open MeasureTheory Complex ProbabilityTheory Filter
open scoped NNReal Topology
noncomputable section

def packetAmp (v : ℝ≥0) (k : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (2*Real.pi*v))⁻¹ * Real.exp (-(k^2)/(4*v))
def packet (v : ℝ≥0) (k : ℝ) : ℂ := (packetAmp v k:ℝ)

theorem packet_density (v : ℝ≥0) (k : ℝ) :
    ‖packet v k‖^2 = gaussianPDFReal 0 v k := by
  simp only [packet,Complex.norm_real,Real.norm_eq_abs,sq_abs,packetAmp,mul_pow,
    Real.sq_sqrt (inv_nonneg.mpr (Real.sqrt_nonneg _)),gaussianPDFReal,sub_zero,
    pow_two (Real.exp _),←Real.exp_add]
  congr 2;ring

theorem packet_L2 (v : ℝ≥0) (hv : v≠0) :
    MemLp (packet v) 2 ∧ (∫ k : ℝ, ‖packet v k‖^2)=1 := by
  constructor
  · apply (memLp_two_iff_integrable_sq_norm (by unfold packet packetAmp;fun_prop)).2
    simp_rw [packet_density]
    exact integrable_gaussianPDFReal 0 v
  · simp_rw [packet_density]
    exact integral_gaussianPDFReal_eq_one 0 hv

theorem packet_two_moments (v : ℝ≥0) (hv : v≠0) :
    (∫ k : ℝ, gaussianPDFReal 0 v k*k)=0 ∧ (∫ k : ℝ, gaussianPDFReal 0 v k*k^2)=(v:ℝ) := by
  have m := integral_id_gaussianReal (μ:=0) (v:=v)
  have n := variance_fun_id_gaussianReal (μ:=0) (v:=v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at n
  simp only [m,sub_zero] at n
  rw [integral_gaussianReal_eq_integral_smul hv] at m n
  exact ⟨m,n⟩

private theorem packet_diff (v : ℝ≥0) (k : ℝ) :
    HasDerivAt (packet v) (((-k/(2*v):ℝ):ℂ)*packet v k) k := by
  have h : HasDerivAt (fun q : ℝ => -(q^2)/(4*v)) (-k/(2*v)) k := by
    have t := (((hasDerivAt_id k).pow 2).neg).div_const (4*(v:ℝ))
    change HasDerivAt (fun q : ℝ => -(q^2)/(4*v)) _ k at t
    convert t using 1
    simp;ring
  have t := h.exp.const_mul (Real.sqrt (Real.sqrt (2*Real.pi*v))⁻¹)
  have d := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt k t
  change HasDerivAt (packet v) (Complex.ofReal (Real.sqrt (Real.sqrt (2*Real.pi*v))⁻¹ *
      (Real.exp (-(k^2)/(4*v)) * (-k/(2*v))))) k at d
  convert d using 1
  unfold packet packetAmp;push_cast;ring

def packetCoeff (ℏ t : ℝ) (v : ℝ≥0) : ℂ :=
  (t*(2*Real.pi*ℏ):ℝ) - ((1/(4*Real.pi*(v:ℝ)):ℝ):ℂ)*I

theorem packet_position (ℏ t : ℝ) (hh : ℏ≠0) (v : ℝ≥0) (k : ℝ) :
    xAfter ℏ t (packet v) k=packetCoeff ℏ t v*(k:ℂ)*packet v k := by
  rw [actual_multiplier_heisenberg _ _ hh _ fun q => (packet_diff _ q).differentiableAt]
  unfold xOp pOp packetCoeff
  dsimp only
  rw [(packet_diff v k).deriv];push_cast;ring

theorem packet_quadratic_read (v : ℝ≥0) (hv : v ≠0) (c : ℂ) :
    (∫ k : ℝ, (star (packet v k)*(c*k*packet v k)).re)=0 ∧
    (∫ k : ℝ, ‖c*k*packet v k‖^2)=‖c‖^2*v := by
  obtain ⟨m,n⟩:=packet_two_moments v hv
  have r (k : ℝ) : (star (packet v k)*(c*k*packet v k)).re=c.re*(gaussianPDFReal 0 v k*k) := by
    rw [←packet_density];unfold packet
    simp [Complex.mul_re,Complex.mul_im,Complex.norm_real,Real.norm_eq_abs,sq_abs,pow_two]
    ring
  have s (k : ℝ) : ‖c*k*packet v k‖^2=‖c‖^2*(gaussianPDFReal 0 v k*k^2) := by
    rw [←packet_density];simp [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs];ring
  simp_rw [r,s,integral_const_mul,m,n,mul_zero]
  simp

/-- The actual real first moment vanishes, so the displayed second moment is
the variance; its imaginary expectation is also zero (odd integrand). -/
theorem packet_position_variance (ℏ t : ℝ) (hh : ℏ≠0) (v : ℝ≥0) (hv : v≠0) :
    (∫ k : ℝ, (star (packet v k)*xAfter ℏ t (packet v) k).re)=0 ∧
    (∫ k : ℝ, ‖xAfter ℏ t (packet v) k‖^2)=
      ((t*(2*Real.pi*ℏ))^2+(1/(4*Real.pi*(v:ℝ)))^2)*v := by
  simp_rw [packet_position _ _ hh]
  have z:=packet_quadratic_read v hv (packetCoeff ℏ t v)
  rw [Complex.sq_norm] at z
  simpa [packetCoeff,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two] using z

/-- Variance of k chosen by the physical clock and ℏ, NOT an independent
oscillator scale. At ±T/2 this gives ℏT/2; at zero it gives ℏT/4. -/
def bestVar (ℏ T : ℝ) (hh : 0<ℏ) (ht : 0<T) : ℝ≥0 :=
  ⟨1/(4*Real.pi^2*ℏ*T),by positivity⟩

theorem best_packet_width (ℏ T t : ℝ) (hh : 0<ℏ) (ht : 0<T) :
    let v := bestVar ℏ T hh ht
    (∫ k : ℝ, ‖xAfter ℏ t (packet v) k‖^2)=ℏ*T/4+t^2*(ℏ/T) := by
  let v := bestVar ℏ T hh ht
  have vp : 0<(v:ℝ) := by change 0<1/(4*Real.pi^2*ℏ*T);positivity
  have h := (packet_position_variance ℏ t hh.ne' v (by exact_mod_cast vp.ne')).2
  change (∫ k : ℝ, ‖xAfter ℏ t (packet v) k‖^2)=_
  rw [h]
  rw [show (v:ℝ)=1/(4*Real.pi^2*ℏ*T) from rfl]
  field_simp [Real.pi_ne_zero,hh.ne',ht.ne'];ring

theorem best_packet_endpoints (ℏ T t : ℝ) (hh : 0<ℏ) (ht : 0<T) (ha : 0≤t) (hb : t≤T) :
    let v := bestVar ℏ T hh ht
    (∫ k : ℝ, ‖xAfter ℏ (-T/2) (packet v) k‖^2)=ℏ*T/2 ∧
    (∫ k : ℝ, ‖xAfter ℏ (T/2) (packet v) k‖^2)=ℏ*T/2 ∧
    (∫ k : ℝ, ‖xAfter ℏ (t-T/2) (packet v) k‖^2)≤ℏ*T/2 := by
  dsimp only
  rw [best_packet_width,best_packet_width,best_packet_width]
  refine ⟨?_,?_,zero_covariance_packet ℏ T t hh ht ha hb⟩ <;> field_simp <;> ring

#print axioms packet_density
#print axioms packet_L2
#print axioms packet_two_moments
#print axioms packet_position
#print axioms packet_quadratic_read
#print axioms packet_position_variance
#print axioms best_packet_width
#print axioms best_packet_endpoints
end
end SAQG.Causal.Section12
