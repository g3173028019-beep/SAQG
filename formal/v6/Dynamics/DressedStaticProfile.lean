import Dynamics.DressedFluxProjection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! §18.04's example of static impedance normalization. The half-line
profile is evaluated only as a prescribed static test, not introduced
as a new propagating degree of freedom in the body. -/
noncomputable section
namespace SAQG.Full.Dynamics
open MeasureTheory Set
set_option maxHeartbeats 850000

def staticImpedanceProfile (m z s : ℝ) : ℝ := z*Real.exp ((-m)*s)

theorem static_impedance_profile_deriv (m z s : ℝ) :
    HasDerivAt (staticImpedanceProfile m z) ((-m)*staticImpedanceProfile m z s) s := by
  have hId : HasDerivAt (fun u : ℝ => u) 1 s := hasDerivAt_id s
  have h₁ : HasDerivAt (fun u : ℝ => (-m)*u) (-m) s := by
    simpa only [id,mul_one] using hId.const_mul (-m)
  convert h₁.exp.const_mul z using 1 <;> (try unfold staticImpedanceProfile) <;> ring

theorem static_impedance_profile_energy_density (m z s : ℝ) :
    (deriv (staticImpedanceProfile m z) s)^2 + m^2*(staticImpedanceProfile m z s)^2 =
      (2*m^2*z^2)*Real.exp ((-2*m)*s) := by
  rw [(static_impedance_profile_deriv m z s).deriv]
  have hE : Real.exp ((-2*m)*s)=(Real.exp ((-m)*s))^2 := by
    rw [show (-2*m)*s=(-m)*s+(-m)*s by ring,Real.exp_add,pow_two]
  rw [hE]
  unfold staticImpedanceProfile
  ring

theorem exact_static_impedance_work (m z : ℝ) (hm : 0<m) :
    let u := staticImpedanceProfile m z
    u 0=z ∧ IntegrableOn (fun s => (deriv u s)^2+m^2*(u s)^2) (Ioi 0) ∧
      (∫ s in Ioi (0:ℝ), (deriv u s)^2+m^2*(u s)^2)=m*z^2 ∧
      (Real.sqrt m*z)^2=m*z^2 := by
  intro u
  have he : (fun s => (deriv u s)^2+m^2*(u s)^2)=
      fun s => (2*m^2*z^2)*Real.exp ((-2*m)*s) :=
    funext (static_impedance_profile_energy_density m z)
  have hn : (-2:ℝ)*m<0 := by linarith
  refine ⟨by simp [u,staticImpedanceProfile],?_,?_,?_⟩
  · rw [he]
    exact (integrableOn_exp_mul_Ioi hn 0).const_mul _
  · rw [he,integral_const_mul,integral_exp_mul_Ioi hn, mul_zero,Real.exp_zero]
    field_simp [hm.ne']
    <;> ring
  · rw [mul_pow,Real.sq_sqrt hm.le]

#print axioms static_impedance_profile_deriv
#print axioms exact_static_impedance_work
end SAQG.Full.Dynamics
