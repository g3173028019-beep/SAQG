import Dynamics.PairSpectrum
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! §15.2: exact unbounded momentum change of variable for the actual
resolved equal-mass guide Hessian. The prescribed pair frequency is a
physical premise; the Jacobian and normalization are derived. -/
namespace SAQG.Full.Dynamics
open Set MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 440000

def commutingEnergy (y k : ℝ) : ℝ := Real.sqrt (k^2+y)
def commutingVelocity (y k : ℝ) : ℝ := (1+k/commutingEnergy y k)/2

theorem commuting_energy_pos {y : ℝ} (hy : 0<y) (k : ℝ) : 0<commutingEnergy y k :=
  Real.sqrt_pos.2 (by positivity)

theorem commuting_energy_sq {y : ℝ} (hy : 0<y) (k : ℝ) : (commutingEnergy y k)^2=k^2+y :=
  Real.sq_sqrt (by positivity)

theorem commuting_velocity_range {y : ℝ} (hy : 0<y) (k : ℝ) :
    commutingVelocity y k∈Ioo (0:ℝ) 1 := by
  have ep := commuting_energy_pos hy k
  have es := commuting_energy_sq hy k
  have L : |k|<commutingEnergy y k := by
    apply lt_of_pow_lt_pow_left₀ 2 ep.le
    rw [sq_abs,es]
    linarith
  have Q : |k/commutingEnergy y k|<1 := by
    rw [abs_div,abs_of_pos ep,div_lt_one ep]
    exact L
  have T := abs_lt.mp Q
  exact ⟨by unfold commutingVelocity; linarith [T.1],by unfold commutingVelocity; linarith [T.2]⟩

theorem commuting_velocity_hasDerivAt {y : ℝ} (hy : 0<y) (k : ℝ) :
    HasDerivAt (commutingVelocity y) (y/(2*(commutingEnergy y k)^3)) k := by
  let e := commutingEnergy y k
  have ep : 0<e := commuting_energy_pos hy k
  have J : HasDerivAt (fun k : ℝ => k^2+y) (2*k) k := by
    simpa only [Pi.pow_apply,id_eq,show (2:ℕ)-1=1 from rfl,pow_one,mul_one,Nat.cast_ofNat] using
      (((hasDerivAt_id k).pow 2).add_const y)
  have D := J.sqrt (show k^2+y≠0 by positivity)
  change HasDerivAt (commutingEnergy y) ((2*k)/(2*e)) k at D
  have G := (((hasDerivAt_id k).div D ep.ne').const_add 1).div_const 2
  have E : (1*e-k*((2*k)/(2*e)))/e^2/2=y/(2*e^3) := by
    field_simp [ep.ne']
    have h : e^2=k^2+y := commuting_energy_sq hy k
    nlinarith
  change HasDerivAt (commutingVelocity y) ((1*e-k*((2*k)/(2*e)))/e^2/2) k at G
  rwa [E] at G

theorem commuting_velocity_image {y : ℝ} (hy : 0<y) :
    commutingVelocity y '' (univ:Set ℝ)=Ioo (0:ℝ) 1 := by
  ext u
  constructor
  · rintro ⟨k,_,rfl⟩
    exact commuting_velocity_range hy k
  · intro hu
    let v := 2*u-1
    let d := 1-v^2
    have vv : -1<v ∧ v<1 := by constructor <;> dsimp [v] <;> linarith [hu.1,hu.2]
    have dp : 0<d := by
      have p := mul_pos (sub_pos.mpr vv.2) (by linarith [vv.1] : 0<1+v)
      dsimp [d]
      nlinarith
    let k := v*Real.sqrt y/Real.sqrt d
    have hd : Real.sqrt d≠0 := (Real.sqrt_pos.2 dp).ne'
    have he : Real.sqrt y≠0 := (Real.sqrt_pos.2 hy).ne'
    have K : k^2+y=y/d := by
      rw [show k^2=v^2*y/d by unfold k; rw [div_pow,mul_pow,Real.sq_sqrt hy.le,Real.sq_sqrt dp.le]]
      field_simp [dp.ne']
      unfold d
      ring
    have E : commutingEnergy y k=Real.sqrt y/Real.sqrt d := by
      rw [commutingEnergy,K,Real.sqrt_div hy.le]
    refine ⟨k,mem_univ _,?_⟩
    change (1+k/commutingEnergy y k)/2=u
    rw [E,show k/(Real.sqrt y/Real.sqrt d)=v by unfold k; field_simp [hd,he]]
    unfold v
    ring

theorem commuting_velocity_pole {y : ℝ} (hy : 0<y) (k : ℝ) :
    y/parameterFraction (commutingVelocity y k)=4*(commutingEnergy y k)^2 := by
  let e := commutingEnergy y k
  have ep : 0<e := commuting_energy_pos hy k
  have q : parameterFraction (commutingVelocity y k)=y/(4*e^2) := by
    change ((1+k/e)/2)*(1-(1+k/e)/2)=y/(4*e^2)
    field_simp [ep.ne']
    have h : e^2=k^2+y := commuting_energy_sq hy k
    nlinarith
  rw [q]
  field_simp [hy.ne',ep.ne']
  rfl

private theorem commuting_velocity_inj {y : ℝ} (hy : 0<y) : Function.Injective (commutingVelocity y) := by
  apply StrictMono.injective
  apply strictMono_of_deriv_pos
  intro k
  rw [(commuting_velocity_hasDerivAt hy k).deriv]
  exact div_pos hy (mul_pos (by norm_num) (pow_pos (commuting_energy_pos hy k) _))

theorem commuting_resolved_hessian_velocity {y : ℝ} (hy : 0<y) (g : ℝ→ℝ) :
    (∫ k : ℝ, g (4*(commutingEnergy y k)^2)/(8*(commutingEnergy y k)^3)) =
      (1/(4*y))*(∫ u in Ioo (0:ℝ) 1, g (y/parameterFraction u)) := by
  have T := integral_image_eq_integral_abs_deriv_smul (f:=commutingVelocity y)
    (f':=fun k => y/(2*(commutingEnergy y k)^3)) MeasurableSet.univ
    (fun k _ => (commuting_velocity_hasDerivAt hy k).hasDerivWithinAt)
    (commuting_velocity_inj hy).injOn (fun u => g (y/parameterFraction u))
  rw [commuting_velocity_image hy,Measure.restrict_univ] at T
  rw [T,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun k => by
    change g (4*(commutingEnergy y k)^2)/(8*(commutingEnergy y k)^3)=
      (1/(4*y))*(|y/(2*(commutingEnergy y k)^3)| • g (y/parameterFraction (commutingVelocity y k)))
    rw [commuting_velocity_pole hy k,abs_of_pos (div_pos hy (by positivity [commuting_energy_pos hy k])),smul_eq_mul]
    field_simp [hy.ne',(commuting_energy_pos hy k).ne']
    ring

theorem commuting_resolved_hessian_nonlinear_frequency {y : ℝ} (hy : 0<y) (M : ℝ) (g : ℝ→ℝ) :
    (M/(4*Real.pi)) *
      (∫ k : ℝ, (g (4*(commutingEnergy y k)^2)/(8*(commutingEnergy y k)^3))/(2*Real.pi)) =
    (M/(32*Real.pi^2))*(∫ u in Ioo (0:ℝ) 1, g (y/parameterFraction u)/y) := by
  rw [integral_div,integral_div,commuting_resolved_hessian_velocity hy]
  field_simp [hy.ne',Real.pi_ne_zero]
  ring

theorem commuting_half_vacuum_mixed_derivative {y : ℝ} (hy : 0<y) (k : ℝ) :
    HasDerivAt (fun y => deriv (fun d => -(commutingEnergy d k)/2) y)
      (1/(8*(commutingEnergy y k)^3)) y := by
  let e := commutingEnergy y k
  have ep : 0<e := commuting_energy_pos hy k
  have J {u : ℝ} (hu : 0<u) :
      HasDerivAt (fun t => -(commutingEnergy t k)/2) (-(1/(2*commutingEnergy u k))/2) u := by
    have D := ((hasDerivAt_id u).const_add (k^2)).sqrt (show k^2+u≠0 by positivity)
    exact D.neg.div_const 2
  have D := ((hasDerivAt_id y).const_add (k^2)).sqrt (show k^2+y≠0 by positivity)
  change HasDerivAt (fun t => commutingEnergy t k) (1/(2*e)) y at D
  have V : HasDerivAt (fun t => (1:ℝ)/(2*commutingEnergy t k))
      ((0*(2*e)-1*(2*(1/(2*e))))/(2*e)^2) y :=
    (hasDerivAt_const y (1:ℝ)).fun_div (D.const_mul 2) (show 2*e≠0 by positivity)
  have G := V.neg.div_const 2
  have L : -((0*(2*e)-1*(2*(1/(2*e))))/(2*e)^2)/2=1/(8*e^3) := by
    field_simp [ep.ne']
    ring
  have G' : HasDerivAt (fun t => -(1/(2*commutingEnergy t k))/2)
      (-((0*(2*e)-1*(2*(1/(2*e))))/(2*e)^2)/2) y := by
    simpa only [Pi.neg_apply] using G
  rw [L] at G'
  refine G'.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with u hu
  exact (J hu).deriv

#print axioms commuting_velocity_hasDerivAt
#print axioms commuting_resolved_hessian_nonlinear_frequency
#print axioms commuting_half_vacuum_mixed_derivative
end
end SAQG.Full.Dynamics
