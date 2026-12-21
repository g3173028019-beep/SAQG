import Foundation.EndpointColorEuler

/-! Source 296–328: actual diagonal SU(3) color singlet cap on a
selected (accepted) shape slice, with the two occupied representations
`3` and `3̄`. A two-end color wavefunction is a matrix acted on by
conjugation. This is an allowed color projector, not a unique one. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

noncomputable def contactColorSinglet (ψ : Mat3) : Mat3 :=
  (ψ.trace / 3) • (1 : Mat3)

theorem contactColorSinglet_trace (ψ : Mat3) : (contactColorSinglet ψ).trace = ψ.trace := by
  unfold contactColorSinglet
  rw [Matrix.trace_smul, Matrix.trace_one]
  norm_num

theorem contactColorSinglet_idempotent (ψ : Mat3) :
    contactColorSinglet (contactColorSinglet ψ) = contactColorSinglet ψ := by
  unfold contactColorSinglet
  rw [show ((ψ.trace / 3) • (1 : Mat3)).trace = ψ.trace from contactColorSinglet_trace ψ]

theorem contactColorSinglet_star (ψ : Mat3) :
    star (contactColorSinglet ψ) = contactColorSinglet (star ψ) := by
  unfold contactColorSinglet
  rw [star_smul,star_one,star_div₀,← Matrix.trace_conjTranspose,← Matrix.star_eq_conjTranspose]
  norm_num

theorem contactColorSinglet_pair (ψ η : Mat3) :
    endpointRealPair ψ (contactColorSinglet η) = endpointRealPair η (contactColorSinglet ψ) := by
  rw [← endpointRealPair_symm (contactColorSinglet ψ) η]
  unfold endpointRealPair
  rw [contactColorSinglet_star]
  unfold contactColorSinglet
  rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul, Matrix.trace_smul, Matrix.trace_smul]
  change ((η.trace / 3) * (star ψ).trace).re = (((star ψ).trace / 3) * η.trace).re
  congr 1
  ring

theorem contactColorSinglet_conjugation (g : Matrix.specialUnitaryGroup (Fin 3) ℂ) (ψ : Mat3) :
    contactColorSinglet ((g : Mat3) * ψ * star (g : Mat3)) =
      (g : Mat3) * contactColorSinglet ψ * star (g : Mat3) := by
  have hi : star (g : Mat3) * (g : Mat3) = 1 := Matrix.mem_unitaryGroup_iff'.mp g.2.1
  have hj : (g : Mat3) * star (g : Mat3) = 1 := Matrix.mem_unitaryGroup_iff.mp g.2.1
  unfold contactColorSinglet
  rw [Matrix.trace_mul_cycle,hi,one_mul,mul_smul_comm,mul_one,smul_mul_assoc,hj]

noncomputable def contactColorHamiltonian (E J : ℝ) (ψ : Mat3) : Mat3 :=
  (E + J) • ψ - J • contactColorSinglet ψ

theorem contactColorHamiltonian_hasDerivAt (E J : ℝ) {ψ : ℝ → Mat3} {t : ℝ} {V : Mat3}
    (hψ : HasDerivAt ψ V t) :
    HasDerivAt (fun s => contactColorHamiltonian E J (ψ s)) (contactColorHamiltonian E J V) t := by
  have ht : HasDerivAt (fun s => (ψ s).trace) V.trace t :=
    traceCLM.hasFDerivAt.comp_hasDerivAt t hψ
  exact (hψ.const_smul (E+J)).sub (((ht.div_const 3).smul_const (1 : Mat3)).const_smul J)

theorem contactRealPair_smul_right (ψ η : Mat3) (r : ℝ) :
    endpointRealPair ψ (r • η) = r * endpointRealPair ψ η := by
  simp [endpointRealPair,Matrix.trace_smul]

theorem contactColorHamiltonian_pair (E J : ℝ) (ψ η : Mat3) :
    endpointRealPair ψ (contactColorHamiltonian E J η) =
      endpointRealPair η (contactColorHamiltonian E J ψ) := by
  simp only [contactColorHamiltonian,endpointRealPair_sub_right,contactRealPair_smul_right]
  rw [endpointRealPair_symm ψ η, contactColorSinglet_pair ψ η]

noncomputable def capColorResidual (ℏ E J : ℝ) (K ψ V : Mat3) : Mat3 :=
  endpointScale ℏ • (V + comm K ψ) - contactColorHamiltonian E J ψ

noncomputable def capColorAction (ℏ E J : ℝ) (K ψ V : Mat3) : ℝ :=
  endpointRealPair ψ (capColorResidual ℏ E J K ψ V)

theorem capColor_state_variation (ℏ E J : ℝ) (K ψ V η W : Mat3) :
    HasDerivAt (fun s : ℝ => capColorAction ℏ E J K (ψ+s • η) (V+s • W))
      (endpointRealPair η (capColorResidual ℏ E J K ψ V) +
        endpointRealPair ψ (capColorResidual ℏ E J K η W)) 0 := by
  have hψ : HasDerivAt (fun s : ℝ => ψ+s • η) η 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const η).const_add ψ
  have hV : HasDerivAt (fun s : ℝ => V+s • W) W 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const W).const_add V
  have hC : HasDerivAt (fun s : ℝ => comm K (ψ+s • η)) (comm K η) 0 :=
    (hψ.const_mul K).sub (hψ.mul_const K)
  have hR : HasDerivAt (fun s : ℝ => capColorResidual ℏ E J K (ψ+s • η) (V+s • W))
      (capColorResidual ℏ E J K η W) 0 :=
    ((hV.add hC).const_smul (endpointScale ℏ)).sub (contactColorHamiltonian_hasDerivAt E J hψ)
  have hs : HasDerivAt (fun s : ℝ => star (ψ+s • η)) (star η) 0 :=
    daggerCLM.hasFDerivAt.comp_hasDerivAt 0 hψ
  have h := (Complex.reCLM.comp traceCLM).hasFDerivAt.comp_hasDerivAt 0 (hs.mul hR)
  change HasDerivAt (fun s : ℝ => (Matrix.trace
    (star (ψ+s • η) * capColorResidual ℏ E J K (ψ+s • η) (V+s • W))).re) _ 0
  convert h using 1
  · funext s
    rfl
  · change _ = (Matrix.trace (star η *
      capColorResidual ℏ E J K (ψ+(0:ℝ) • η) (V+(0:ℝ) • W) +
      star (ψ+(0:ℝ) • η) * capColorResidual ℏ E J K η W)).re
    simp only [zero_smul,add_zero,Matrix.trace_add,Complex.add_re,endpointRealPair]

theorem contactRealPair_mul_rightAdjoint (P Q A : Mat3) :
    endpointRealPair P (Q*A) = endpointRealPair (P*star A) Q := by
  unfold endpointRealPair
  rw [star_mul,star_star,← mul_assoc,Matrix.trace_mul_comm (star P*Q) A,mul_assoc]

theorem capColorEuler_split (ℏ E J : ℝ) (K ψ V η W : Mat3) (hK : star K = -K) :
    endpointRealPair η (capColorResidual ℏ E J K ψ V) +
      endpointRealPair ψ (capColorResidual ℏ E J K η W) =
    2 * endpointRealPair η (capColorResidual ℏ E J K ψ V) +
      endpointStateCornerRate ℏ ψ V η W := by
  let c := endpointScale ℏ
  have hσ : star c = -c := by simp [c,endpointScale]
  have hAnti (P Q : Mat3) : endpointRealPair P (c • Q) = -endpointRealPair Q (c • P) := by
    rw [endpointRealPair_complex_adj,hσ,neg_smul,endpointRealPair_neg_left,
      endpointRealPair_symm (c • P) Q]
  have hLeft : endpointRealPair ψ (c • (K*η)) = endpointRealPair η (c • (K*ψ)) := by
    rw [← mul_smul_comm,endpointRealPair_mul_leftAdjoint,hK,neg_mul,
      endpointRealPair_neg_left,hAnti,neg_neg]
  have hRight : endpointRealPair ψ (c • (η*K)) = endpointRealPair η (c • (ψ*K)) := by
    rw [← smul_mul_assoc,contactRealPair_mul_rightAdjoint,hK,mul_neg,
      endpointRealPair_neg_left,hAnti,neg_neg]
  change _ = _ + (endpointRealPair V (c • η) + endpointRealPair ψ (c • W))
  unfold capColorResidual
  change endpointRealPair _ (c • _ - _) + endpointRealPair _ (c • _ - _) = _
  simp only [comm,smul_add,smul_sub,endpointRealPair_sub_right,endpointRealPair_add_right,
    hLeft,hRight,contactColorHamiltonian_pair E J ψ η]
  rw [hAnti V η]
  ring

theorem capColorEuler_vanishes_iff (ℏ E J : ℝ) (K ψ V : Mat3) (hK : star K = -K) :
    (∀ η W : Mat3,
      deriv (fun s : ℝ => capColorAction ℏ E J K (ψ+s • η) (V+s • W)) 0
        = endpointStateCornerRate ℏ ψ V η W) ↔
    capColorResidual ℏ E J K ψ V = 0 := by
  constructor
  · intro h
    let R := capColorResidual ℏ E J K ψ V
    have he := h R 0
    rw [(capColor_state_variation ℏ E J K ψ V R 0).deriv,
      capColorEuler_split ℏ E J K ψ V R 0 hK] at he
    apply endpointRealPair_self_zero
    change 2*endpointRealPair R R + _ = _ at he
    linarith
  · intro h η W
    rw [(capColor_state_variation ℏ E J K ψ V η W).deriv,
      capColorEuler_split ℏ E J K ψ V η W hK,h]
    simp [endpointRealPair]

end SAQG.Foundation.WessZumino
