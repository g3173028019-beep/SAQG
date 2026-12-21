import Foundation.StripParallelPersistence

/-! A genuine finite fundamental-colour specialization of the local
first order endpoint term. Three columns can carry spectator copies;
one nonzero column is a single fundamental colour amplitude. The
connection source is derived from the action, and its transport
from the actual matrix first-order equation. An exchange term is
explicit, not inferred from neutrality or from a free Hamiltonian. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ComplexConjugate
namespace SAQG.Foundation.WessZumino

noncomputable def endpointColorDensity (ψ : Mat3) : Mat3 := ψ * star ψ

noncomputable def projectTracelessColor (R : Mat3) : Mat3 :=
  R - (R.trace / 3) • (1 : Mat3)

noncomputable def endpointScale (ℏ : ℝ) : ℂ := Complex.I * (ℏ : ℂ)

noncomputable def endpointColorCharge (ℏ : ℝ) (ψ : Mat3) : Mat3 :=
  -(endpointScale ℏ • projectTracelessColor (endpointColorDensity ψ))

theorem projectTracelessColor_add (R S : Mat3) :
    projectTracelessColor (R+S) = projectTracelessColor R + projectTracelessColor S := by
  unfold projectTracelessColor
  rw [Matrix.trace_add,add_div,add_smul]
  abel

theorem projectTracelessColor_sub (R S : Mat3) :
    projectTracelessColor (R-S) = projectTracelessColor R - projectTracelessColor S := by
  unfold projectTracelessColor
  rw [Matrix.trace_sub,sub_div,sub_smul]
  abel

theorem projectTracelessColor_trace (R : Mat3) :
    (projectTracelessColor R).trace = 0 := by
  unfold projectTracelessColor
  rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one]
  norm_num

theorem projectTracelessColor_star (R : Mat3) :
    star (projectTracelessColor R) = projectTracelessColor (star R) := by
  unfold projectTracelessColor
  rw [star_sub,star_smul,star_one,star_div₀,← Matrix.trace_conjTranspose,← Matrix.star_eq_conjTranspose]
  norm_num

theorem endpointColorDensity_hermitian (ψ : Mat3) :
    star (endpointColorDensity ψ) = endpointColorDensity ψ := by
  unfold endpointColorDensity
  rw [star_mul,star_star]

theorem endpointColorCharge_mem_su3 (ℏ : ℝ) (ψ : Mat3) : endpointColorCharge ℏ ψ ∈ su3SourceSpace := by
  change star (endpointColorCharge ℏ ψ) = -endpointColorCharge ℏ ψ ∧
      (endpointColorCharge ℏ ψ).trace = 0
  have hS : star (endpointScale ℏ) = -endpointScale ℏ := by
    simp [endpointScale]
  constructor
  · unfold endpointColorCharge
    rw [star_neg,star_smul,hS,projectTracelessColor_star,endpointColorDensity_hermitian,neg_smul]
  · simp [endpointColorCharge,Matrix.trace_neg,Matrix.trace_smul,projectTracelessColor_trace]

noncomputable def endpointColorActionDensity (ℏ : ℝ) (K H ψ V : Mat3) : ℝ :=
  (Matrix.trace (endpointScale ℏ • (star ψ * (V + K*ψ)) - star ψ*H*ψ)).re

theorem endpointColorCharge_pair (ℏ : ℝ) (ψ R : Mat3) (hR : R ∈ su3SourceSpace) :
    cutTracePair (endpointColorCharge ℏ ψ) R =
      (Matrix.trace (endpointScale ℏ • (star ψ * (R*ψ)))).re := by
  have ht : R.trace = 0 := hR.2
  have htrace : Matrix.trace (ψ * star ψ * R) = Matrix.trace (star ψ * (R * ψ)) := by
    rw [← Matrix.mul_assoc (star ψ) R ψ,Matrix.trace_mul_cycle (star ψ) R ψ]
  unfold endpointColorCharge cutTracePair projectTracelessColor endpointColorDensity
  rw [neg_mul,smul_mul_assoc,sub_mul,smul_mul_assoc,one_mul,Matrix.trace_neg,
    Complex.neg_re,neg_neg,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_smul,ht,smul_zero,sub_zero,
    Matrix.trace_smul,htrace]

theorem endpointColorActionDensity_affineConnection (ℏ : ℝ) (K H ψ V R : Mat3)
    (hR : R ∈ su3SourceSpace) (s : ℝ) :
    endpointColorActionDensity ℏ (K+s • R) H ψ V =
      endpointColorActionDensity ℏ K H ψ V + s * cutTracePair (endpointColorCharge ℏ ψ) R := by
  rw [endpointColorCharge_pair ℏ ψ R hR]
  unfold endpointColorActionDensity
  simp only [add_mul,smul_mul_assoc,mul_add,mul_smul_comm,smul_add,smul_comm
    (endpointScale ℏ) s,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,Complex.sub_re,
    Complex.add_re,Complex.smul_re,smul_eq_mul]
  ring

theorem endpointColorActionDensity_connection_variation (ℏ : ℝ) (K H ψ V R : Mat3)
    (hR : R ∈ su3SourceSpace) :
    HasDerivAt (fun s : ℝ => endpointColorActionDensity ℏ (K+s • R) H ψ V)
      (cutTracePair (endpointColorCharge ℏ ψ) R) 0 := by
  have he := funext (endpointColorActionDensity_affineConnection ℏ K H ψ V R hR)
  rw [he]
  have h : HasDerivAt (fun s : ℝ => endpointColorActionDensity ℏ K H ψ V +
      s * cutTracePair (endpointColorCharge ℏ ψ) R) (1*cutTracePair (endpointColorCharge ℏ ψ) R) 0 :=
    (hasDerivAt_id (0:ℝ)).mul_const _ |>.const_add _
  simpa only [one_mul] using h

noncomputable def endpointSchrSkew (ℏ : ℝ) (H : Mat3) : Mat3 :=
  (- Complex.I / (ℏ : ℂ)) • H

theorem endpointSchrSkew_antihermitian (ℏ : ℝ) (H : Mat3) (hH : star H = H) :
    star (endpointSchrSkew ℏ H) = -endpointSchrSkew ℏ H := by
  unfold endpointSchrSkew
  rw [star_smul, hH,star_div₀,star_neg]
  simp
  rw [neg_div,neg_smul,neg_neg]

noncomputable def endpointDensityExchange (ψ F : Mat3) : Mat3 := F * star ψ + ψ * star F

noncomputable def endpointChargeExchange (ℏ : ℝ) (ψ F : Mat3) : Mat3 :=
  -(endpointScale ℏ • projectTracelessColor (endpointDensityExchange ψ F))

theorem endpointDensity_dynamics (ψ : ℝ → Mat3) (t : ℝ) (K L F : Mat3)
    (hK : star K = -K) (hL : star L = -L)
    (hψ : HasDerivAt ψ (L*ψ t-K*ψ t+F) t) :
    HasDerivAt (fun y => endpointColorDensity (ψ y))
      (comm L (endpointColorDensity (ψ t)) - comm K (endpointColorDensity (ψ t)) +
        endpointDensityExchange (ψ t) F) t := by
  have hStar : HasDerivAt (fun y => star (ψ y)) (star (L*ψ t-K*ψ t+F)) t :=
    daggerCLM.hasFDerivAt.comp_hasDerivAt t hψ
  have h := hψ.mul hStar
  unfold endpointColorDensity endpointDensityExchange comm
  convert h using 1
  rw [star_add,star_sub,star_mul,star_mul,hL,hK]
  noncomm_ring

theorem projectTracelessColor_comm (L R : Mat3) :
    projectTracelessColor (comm L R) = comm L (projectTracelessColor R) := by
  unfold projectTracelessColor comm
  rw [Matrix.trace_sub,Matrix.trace_mul_comm L R,sub_self,zero_div,zero_smul,sub_zero]
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  abel

theorem endpointCharge_of_density_derivative (ℏ : ℝ) (ψ : ℝ → Mat3) (t : ℝ) (R : Mat3)
    (hρ : HasDerivAt (fun y => endpointColorDensity (ψ y)) R t) :
    HasDerivAt (fun y => endpointColorCharge ℏ (ψ y))
      (-(endpointScale ℏ • projectTracelessColor R)) t := by
  have htr : HasDerivAt (fun y => (endpointColorDensity (ψ y)).trace) R.trace t :=
    traceCLM.hasFDerivAt.comp_hasDerivAt t hρ
  have hI : HasDerivAt (fun y => ((endpointColorDensity (ψ y)).trace/3) • (1 : Mat3))
      ((R.trace/3) • (1 : Mat3)) t := (htr.div_const 3).smul_const _
  exact ((hρ.sub hI).const_smul (endpointScale ℏ)).neg

/-- Covariant endpoint charge equation from the actual finite
Schrödinger motion. The exchange amplitude F must come from a
coupling to the adjoining source; F=0 does not absorb arbitrary
ribbon charge. -/
theorem endpointCharge_dynamics (ℏ : ℝ) (ψ : ℝ → Mat3) (t : ℝ) (K H F : Mat3)
    (hK : star K = -K) (hH : star H = H)
    (hψ : HasDerivAt ψ (endpointSchrSkew ℏ H*ψ t - K*ψ t + F) t) :
    HasDerivAt (fun y => endpointColorCharge ℏ (ψ y))
      (comm (endpointSchrSkew ℏ H) (endpointColorCharge ℏ (ψ t)) -
        comm K (endpointColorCharge ℏ (ψ t)) + endpointChargeExchange ℏ (ψ t) F) t := by
  have h := endpointCharge_of_density_derivative ℏ ψ t _
    (endpointDensity_dynamics ψ t K (endpointSchrSkew ℏ H) F hK
      (endpointSchrSkew_antihermitian ℏ H hH) hψ)
  simp only [projectTracelessColor_add,projectTracelessColor_sub,projectTracelessColor_comm] at h
  unfold endpointColorCharge endpointChargeExchange comm at *
  convert h using 1;
    (simp only [smul_add,smul_sub,mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc]; abel)

end SAQG.Foundation.WessZumino
