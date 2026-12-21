import Foundation.WessZuminoField

/-! Local vector gauge change from a smooth SU(3) frame.
Conventions: U^G = G U G⁻¹, D_A U = dU + [A,U],
A^G = G A G⁻¹ - (dG) G⁻¹. The *ordinary* Maurer--Cartan
current has an inhomogeneous extra term. No gauged WZ boundary
functional is supplied by these kinetic-current identities. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def vectorAd (G : SmoothSU3 E) (x : E) (M : Mat3) : Mat3 :=
  G.field x * M * invField G x

theorem vectorAd_mul (G : SmoothSU3 E) (x : E) (M N : Mat3) :
    vectorAd G x (M*N) = vectorAd G x M * vectorAd G x N := by
  unfold vectorAd
  simp only [mul_assoc]
  rw [← mul_assoc (invField G x) (G.field x),invField_left G x,one_mul]

theorem vectorAd_add (G : SmoothSU3 E) (x : E) (M N : Mat3) :
    vectorAd G x (M+N) = vectorAd G x M + vectorAd G x N := by
  unfold vectorAd
  noncomm_ring

theorem vectorAd_sub (G : SmoothSU3 E) (x : E) (M N : Mat3) :
    vectorAd G x (M-N) = vectorAd G x M - vectorAd G x N := by
  unfold vectorAd
  noncomm_ring

theorem vectorAd_comm (G : SmoothSU3 E) (x : E) (M N : Mat3) :
    vectorAd G x (comm M N) = comm (vectorAd G x M) (vectorAd G x N) := by
  unfold comm
  rw [vectorAd_sub,vectorAd_mul,vectorAd_mul]

theorem vectorAd_smul (G : SmoothSU3 E) (x : E) (r : ℝ) (M : Mat3) :
    vectorAd G x (r • M) = r • vectorAd G x M := by
  unfold vectorAd
  rw [mul_smul_comm,smul_mul_assoc]

theorem vectorAd_trace (G : SmoothSU3 E) (x : E) (M : Mat3) :
    Matrix.trace (vectorAd G x M) = Matrix.trace M := by
  unfold vectorAd
  rw [Matrix.trace_mul_comm, ← mul_assoc,invField_left G x,one_mul]

noncomputable def vectorGauge (G U : SmoothSU3 E) : SmoothSU3 E where
  field x := vectorAd G x (U.field x)
  smooth := (G.smooth.mul U.smooth).mul (invField_smooth G)
  unitary_det x := by
    let g : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨G.field x,G.unitary_det x⟩
    have hi : invField G x ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := (star g).property
    exact mul_mem (mul_mem (G.unitary_det x) (U.unitary_det x)) hi

theorem vectorGauge_inverse (G U : SmoothSU3 E) (x : E) :
    invField (vectorGauge G U) x = vectorAd G x (invField U x) := by
  change star (G.field x * U.field x * star (G.field x)) =
    G.field x * star (U.field x) * star (G.field x)
  rw [star_mul,star_mul,star_star,mul_assoc]

noncomputable def gaugeRightCurrent (G : SmoothSU3 E) (x a : E) : Mat3 :=
  dM G.field x a * invField G x

theorem vectorAd_derivative (G : SmoothSU3 E) (f : E → Mat3) (x a : E)
    (hf : DifferentiableAt ℝ f x) :
    dM (fun y => vectorAd G y (f y)) x a =
      vectorAd G x (dM f x a) + comm (gaugeRightCurrent G x a) (vectorAd G x (f x)) := by
  have hg := G.smooth.differentiable (by decide) x
  have hi := (invField_smooth G).differentiable (by decide) x
  change dM (fun y => (G.field y * f y) * invField G y) x a = _
  rw [dM_mul (f := fun y => G.field y * f y) (hg.mul hf) hi,dM_mul hg hf,
    inverse_variation]
  have hL : dM G.field x a * f x * invField G x =
      gaugeRightCurrent G x a * (G.field x * f x * invField G x) := by
    unfold gaugeRightCurrent
    symm
    simp only [mul_assoc]
    rw [← mul_assoc (invField G x) (G.field x),invField_left G x,one_mul]
  rw [add_mul,hL]
  unfold vectorAd comm current gaugeRightCurrent
  noncomm_ring

abbrev ChartConnection (E : Type) := E → E → Mat3

noncomputable def gaugeConnection (G : SmoothSU3 E) (A : ChartConnection E) : ChartConnection E :=
  fun x a => vectorAd G x (A x a) - gaugeRightCurrent G x a

noncomputable def covD (A : ChartConnection E) (f : E → Mat3) (x a : E) : Mat3 :=
  dM f x a + comm (A x a) (f x)

noncomputable def covariantCurrent (A : ChartConnection E) (U : SmoothSU3 E)
    (x a : E) : Mat3 := invField U x * covD A U.field x a

theorem vectorGauge_covD (G : SmoothSU3 E) (A : ChartConnection E)
    (f : E → Mat3) (x a : E) (hf : DifferentiableAt ℝ f x) :
    covD (gaugeConnection G A) (fun y => vectorAd G y (f y)) x a =
      vectorAd G x (covD A f x a) := by
  unfold covD
  rw [vectorAd_derivative G f x a hf,vectorAd_add,vectorAd_comm]
  unfold gaugeConnection comm
  noncomm_ring

theorem vectorGauge_current (G U : SmoothSU3 E) (A : ChartConnection E) (x a : E) :
    covariantCurrent (gaugeConnection G A) (vectorGauge G U) x a =
      vectorAd G x (covariantCurrent A U x a) := by
  unfold covariantCurrent
  rw [vectorGauge_inverse]
  change vectorAd G x (invField U x) *
      covD (gaugeConnection G A) (fun y => vectorAd G y (U.field y)) x a = _
  rw [vectorGauge_covD G A U.field x a (U.smooth.differentiable (by decide) x),← vectorAd_mul]

theorem ordinaryCurrent_vectorGauge (G U : SmoothSU3 E) (x a : E) :
    current (vectorGauge G U) x a =
      vectorAd G x (current U x a) +
        invField (vectorGauge G U) x *
          comm (gaugeRightCurrent G x a) (vectorAd G x (U.field x)) := by
  conv_lhs => unfold current
  change invField (vectorGauge G U) x * dM (fun y => vectorAd G y (U.field y)) x a = _
  rw [vectorAd_derivative G U.field x a (U.smooth.differentiable (by decide) x),mul_add]
  congr 1
  rw [vectorGauge_inverse,← vectorAd_mul]
  rfl

theorem covariantCurrent_split (A : ChartConnection E) (U : SmoothSU3 E) (x a : E) :
    covariantCurrent A U x a =
      current U x a + invField U x * A x a * U.field x - A x a := by
  unfold covariantCurrent covD current comm
  simp only [mul_add,mul_sub, ← mul_assoc, invField_left, one_mul]
  noncomm_ring

end SAQG.Foundation.WessZumino
