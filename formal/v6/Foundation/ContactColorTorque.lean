import Foundation.ContactColorCap

/-! The actual contact cap transfers color between its two ends but
has no net diagonal color source. Both moments come from the same
first-order endpoint action. This does not invent a continuum-to-cap
exchange term. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

noncomputable def capDiagonalCharge (ℏ : ℝ) (ψ : Mat3) : Mat3 :=
  endpointColorCharge ℏ ψ - endpointColorCharge ℏ (star ψ)

theorem capDiagonalCharge_mem (ℏ : ℝ) (ψ : Mat3) :
    capDiagonalCharge ℏ ψ ∈ su3SourceSpace :=
  su3SourceSpace.sub_mem (endpointColorCharge_mem_su3 ℏ ψ)
    (endpointColorCharge_mem_su3 ℏ (star ψ))

theorem capDiagonalCharge_pair (ℏ : ℝ) (ψ R : Mat3) (hR : R ∈ su3SourceSpace) :
    cutTracePair (capDiagonalCharge ℏ ψ) R = endpointRealPair ψ (endpointScale ℏ • comm R ψ) := by
  rw [capDiagonalCharge,cutTracePair_sub_left,endpointColorCharge_pair ℏ ψ R hR,
    endpointColorCharge_pair ℏ (star ψ) R hR, star_star]
  have ht : Matrix.trace (ψ * (R * star ψ)) = Matrix.trace (star ψ * (ψ * R)) := by
    rw [← mul_assoc,Matrix.trace_mul_comm (ψ*R) (star ψ)]
  simp only [Matrix.trace_smul]
  rw [ht]
  simp [endpointRealPair,comm,Matrix.trace_smul,mul_sub,Matrix.trace_sub,Complex.mul_re,Complex.sub_re]

theorem capColor_connection_variation (ℏ E J : ℝ) (K ψ V R : Mat3) (hR : R ∈ su3SourceSpace) :
    HasDerivAt (fun s : ℝ => capColorAction ℏ E J (K+s • R) ψ V)
      (cutTracePair (capDiagonalCharge ℏ ψ) R) 0 := by
  have he (s : ℝ) :
      capColorResidual ℏ E J (K+s • R) ψ V =
        capColorResidual ℏ E J K ψ V + s • (endpointScale ℏ • comm R ψ) := by
    unfold capColorResidual comm
    simp only [add_mul,mul_add,mul_smul_comm,smul_mul_assoc,sub_eq_add_neg,smul_add,smul_neg,
      smul_comm (endpointScale ℏ) s]
    abel
  have hE : (fun s : ℝ => capColorAction ℏ E J (K+s • R) ψ V) =
      fun s : ℝ => capColorAction ℏ E J K ψ V + s * cutTracePair (capDiagonalCharge ℏ ψ) R := by
    funext s
    unfold capColorAction
    rw [he,endpointRealPair_add_right,contactRealPair_smul_right,capDiagonalCharge_pair ℏ ψ R hR]
  rw [hE]
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const _).const_add
    (capColorAction ℏ E J K ψ V)

noncomputable def capColorFrequency (ℏ E J : ℝ) : ℂ :=
  (-Complex.I / (ℏ : ℂ)) * ((E+J : ℝ) : ℂ)

noncomputable def capColorAmplitude (ℏ J : ℝ) (ψ : Mat3) : ℂ :=
  (Complex.I / (ℏ : ℂ)) * (J : ℂ) * (ψ.trace / 3)

theorem capColorFrequency_skew (ℏ E J : ℝ) :
    star (capColorFrequency ℏ E J) = -capColorFrequency ℏ E J := by
  unfold capColorFrequency
  rw [star_mul,star_div₀,star_neg]
  simp
  ring

theorem capColorAmplitude_star (ℏ J : ℝ) (ψ : Mat3) :
    capColorAmplitude ℏ J (star ψ) = -star (capColorAmplitude ℏ J ψ) := by
  unfold capColorAmplitude
  rw [star_mul,star_mul,star_div₀,star_div₀,← Matrix.trace_conjTranspose,← Matrix.star_eq_conjTranspose]
  simp
  ring

theorem capColorVelocity_of_Euler (ℏ E J : ℝ) (hbar : ℏ ≠ 0) (K ψ V : Mat3)
    (hR : capColorResidual ℏ E J K ψ V = 0) :
    V = capColorFrequency ℏ E J • ψ + capColorAmplitude ℏ J ψ • (1 : Mat3) - comm K ψ := by
  have hi : endpointScale ℏ ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hbar)
  have hInv : (endpointScale ℏ)⁻¹ = -Complex.I / (ℏ : ℂ) := by
    have hh : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbar
    apply inv_eq_of_mul_eq_one_right
    unfold endpointScale
    calc
      _ = Complex.I * ((-Complex.I / (ℏ : ℂ)) * (ℏ : ℂ)) := by ring
      _ = 1 := by rw [div_mul_cancel₀ _ hh,mul_neg,Complex.I_mul_I,neg_neg]
  have h := congrArg (fun M : Mat3 => (endpointScale ℏ)⁻¹ • M) (sub_eq_zero.mp hR)
  change (endpointScale ℏ)⁻¹ • (endpointScale ℏ • (V+comm K ψ)) =
    (endpointScale ℏ)⁻¹ • contactColorHamiltonian E J ψ at h
  rw [smul_smul,inv_mul_cancel₀ hi,one_smul,hInv] at h
  apply (eq_sub_iff_add_eq).2
  rw [h]
  unfold contactColorHamiltonian contactColorSinglet capColorFrequency capColorAmplitude
  rw [smul_sub]
  simp only [← Complex.coe_smul,smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

theorem capComm_star (K ψ : Mat3) (hK : star K = -K) :
    star (comm K ψ) = comm K (star ψ) := by
  unfold comm
  rw [star_sub,star_mul,star_mul,hK,mul_neg,neg_mul,neg_sub_neg]

noncomputable def capColorRawTorque (α : ℂ) (ψ : Mat3) : Mat3 :=
  α • star ψ + star α • ψ

theorem capColorDensity_velocity (ψ : ℝ → Mat3) (t : ℝ) (K : Mat3) (c α : ℂ)
    (hK : star K = -K) (hc : star c = -c)
    (hψ : HasDerivAt ψ (c • ψ t+α • (1 : Mat3)-comm K (ψ t)) t) :
    HasDerivAt (fun s => endpointColorDensity (ψ s))
      (-comm K (endpointColorDensity (ψ t)) + capColorRawTorque α (ψ t)) t := by
  have hS : HasDerivAt (fun s => star (ψ s))
      (star (c • ψ t+α • (1 : Mat3)-comm K (ψ t))) t :=
    daggerCLM.hasFDerivAt.comp_hasDerivAt t hψ
  have h := hψ.mul hS
  unfold endpointColorDensity
  convert h using 1
  rw [star_sub, star_add,star_smul,star_smul,star_one,capComm_star K _ hK,hc]
  simp only [capColorRawTorque,comm,add_mul,sub_mul,mul_add,mul_sub,smul_mul_assoc,
    mul_smul_comm, one_mul,mul_one,neg_smul,mul_neg,← mul_assoc]
  abel

theorem capColor_rightDensity_velocity (ψ : ℝ → Mat3) (t : ℝ) (K : Mat3) (c α : ℂ)
    (hK : star K = -K) (hc : star c = -c)
    (hψ : HasDerivAt ψ (c • ψ t+α • (1 : Mat3)-comm K (ψ t)) t) :
    HasDerivAt (fun s => endpointColorDensity (star (ψ s)))
      (-comm K (endpointColorDensity (star (ψ t))) + capColorRawTorque α (ψ t)) t := by
  have hS : HasDerivAt (fun s => star (ψ s))
      (star (c • ψ t+α • (1 : Mat3)-comm K (ψ t))) t :=
    daggerCLM.hasFDerivAt.comp_hasDerivAt t hψ
  rw [star_sub,star_add,star_smul,star_smul,star_one,capComm_star K _ hK] at hS
  have h := capColorDensity_velocity (fun s => star (ψ s)) t K (star c) (star α)
    hK (by rw [star_star,hc,neg_neg]) hS
  simpa only [capColorRawTorque,star_star,add_comm] using h

noncomputable def capColorTorque (ℏ : ℝ) (α : ℂ) (ψ : Mat3) : Mat3 :=
  -(endpointScale ℏ • projectTracelessColor (capColorRawTorque α ψ))

theorem capColorCharge_from_density_velocity (ℏ : ℝ) (ψ : ℝ → Mat3) (t : ℝ) (K : Mat3)
    (R : Mat3) (h : HasDerivAt (fun s => endpointColorDensity (ψ s))
      (-comm K (endpointColorDensity (ψ t)) + R) t) :
    HasDerivAt (fun s => endpointColorCharge ℏ (ψ s))
      (-comm K (endpointColorCharge ℏ (ψ t)) -
        endpointScale ℏ • projectTracelessColor R) t := by
  have hd := endpointCharge_of_density_derivative ℏ ψ t _ h
  have hneg (P : Mat3) : projectTracelessColor (-P) = -projectTracelessColor P := by
    have hz : projectTracelessColor (0 : Mat3) = 0 := by simp [projectTracelessColor]
    simpa [hz] using projectTracelessColor_sub 0 P
  simp only [projectTracelessColor_add,hneg,projectTracelessColor_comm] at hd
  convert hd using 1
  unfold endpointColorCharge comm
  simp only [mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc,smul_add,smul_neg,smul_sub]
  abel

/-- From the actual state Euler equation, the two oriented end
momenta pick up equal and opposite cap torques. No diagonal source
is generated even when the cap exchanges a nonzero end charge. -/
theorem capColor_end_momenta (ℏ E J : ℝ) (hbar : ℏ ≠ 0) (ψ : ℝ → Mat3) (t : ℝ)
    (K V : Mat3) (hK : star K = -K) (hψ : HasDerivAt ψ V t)
    (hE : capColorResidual ℏ E J K (ψ t) V = 0) :
    HasDerivAt (fun s => endpointColorCharge ℏ (ψ s))
      (-comm K (endpointColorCharge ℏ (ψ t)) +
        capColorTorque ℏ (capColorAmplitude ℏ J (ψ t)) (ψ t)) t ∧
    HasDerivAt (fun s => -endpointColorCharge ℏ (star (ψ s)))
      (-comm K (-endpointColorCharge ℏ (star (ψ t))) -
        capColorTorque ℏ (capColorAmplitude ℏ J (ψ t)) (ψ t)) t := by
  rw [capColorVelocity_of_Euler ℏ E J hbar K (ψ t) V hE] at hψ
  have hc := capColorFrequency_skew ℏ E J
  have hL := capColorDensity_velocity ψ t K _ _ hK hc hψ
  have hR := capColor_rightDensity_velocity ψ t K _ _ hK hc hψ
  constructor
  · simpa only [capColorTorque,sub_eq_add_neg] using
      capColorCharge_from_density_velocity ℏ ψ t K _ hL
  · have h := (capColorCharge_from_density_velocity ℏ (fun s => star (ψ s)) t K _ hR).neg
    convert h using 1
    unfold capColorTorque comm
    simp only [mul_neg,neg_mul]
    abel

theorem capColor_diagonal_momentum (ℏ E J : ℝ) (hbar : ℏ ≠ 0) (ψ : ℝ → Mat3) (t : ℝ)
    (K V : Mat3) (hK : star K = -K) (hψ : HasDerivAt ψ V t)
    (hE : capColorResidual ℏ E J K (ψ t) V = 0) :
    HasDerivAt (fun s => capDiagonalCharge ℏ (ψ s))
      (-comm K (capDiagonalCharge ℏ (ψ t))) t := by
  obtain ⟨hl,hr⟩ := capColor_end_momenta ℏ E J hbar ψ t K V hK hψ hE
  have h := hl.add hr
  convert h using 1
  · funext s
    exact sub_eq_add_neg _ _
  · unfold capDiagonalCharge comm
    simp only [mul_sub,sub_mul,mul_neg,neg_mul]
    abel

end SAQG.Foundation.WessZumino
