import Quantum.Section07GroundProjection
import Quantum.MatrixClock

/-! Original §7 actual rail expectation. The positive finite spectral
weights come from the occupied lever's eigenframe and the tested wave,
not from a separate distribution. No Hg–K commutation is used. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace BigOperators Matrix
open Matrix WithLp
namespace SAQG.Quantum.Section07
open MatrixClock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def finiteLeverCoordinates (C : ClockSpec ι) (ψ : Guide ι) : Guide ι :=
  act (C.K_hermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ ψ

def finiteLeverWeights (C : ClockSpec ι) (ψ : Guide ι) (i : ι) : ℝ :=
  ‖finiteLeverCoordinates C ψ i‖^2

theorem finite_lever_weights_nonnegative (C : ClockSpec ι) (ψ : Guide ι) (i : ι) :
    0≤finiteLeverWeights C ψ i := sq_nonneg _

private theorem conjugateGram_inner (U : Matrix ι ι ℂ) (hU : U*Uᴴ=1) (ψ φ : Guide ι) :
    ⟪act Uᴴ ψ,act Uᴴ φ⟫_ℂ=⟪ψ,φ⟫_ℂ := by
  change ⟪Uᴴ.toEuclideanLin ψ,Uᴴ.toEuclideanLin φ⟫_ℂ=_
  rw [←LinearMap.adjoint_inner_right,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_conjTranspose]
  change ⟪ψ,act U (act Uᴴ φ)⟫_ℂ=_
  rw [act_mul,hU,act_one]

theorem finite_lever_weights_mass (C : ClockSpec ι) (ψ : Guide ι) :
    (∑ i,finiteLeverWeights C ψ i)=‖ψ‖^2 := by
  let U := (C.K_hermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U*Uᴴ=1 := Unitary.coe_mul_star_self C.K_hermitian.eigenvectorUnitary
  have h := conjugateGram_inner U hU ψ ψ
  have hn : ‖act Uᴴ ψ‖^2=‖ψ‖^2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜:=ℂ),inner_self_eq_norm_sq_to_K (𝕜:=ℂ)] at h
    apply Complex.ofReal_injective
    push_cast
    exact h
  rw [←hn,PiLp.norm_sq_eq_of_L2]
  rfl

private theorem actual_diagonal_expectation (d : ι→ℝ) (f : Guide ι) :
    measuredExpectation (diagonal (fun i=>(d i:ℂ))).toEuclideanLin f=
      ∑ i,‖f i‖^2*d i := by
  unfold measuredExpectation
  rw [PiLp.inner_apply]
  simp only [Matrix.toEuclideanLin,Matrix.toLpLin_apply,Matrix.mulVec_diagonal,
    WithLp.ofLp_toLp,RCLike.inner_apply]
  let z (i : ι) := ((d i:ℂ)*f i)*star (f i)
  change (∑ i,z i).re=_
  rw [show (∑ i,z i).re=∑ i,(z i).re from map_sum Complex.reCLM z Finset.univ]
  refine Finset.sum_congr rfl (fun i _=>?_ )
  simp only [z,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

private theorem rail_spectral_expectation (C : ClockSpec ι) (d : ι→ℝ) (ψ : Guide ι) :
    let U := (C.K_hermitian.eigenvectorUnitary : Matrix ι ι ℂ)
    measuredExpectation (U*diagonal (fun i=>(d i:ℂ))*Uᴴ).toEuclideanLin ψ=
      ∑ i,finiteLeverWeights C ψ i*d i := by
  dsimp only
  let U := (C.K_hermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let D := diagonal (fun i=>(d i:ℂ))
  have hU : U*Uᴴ=1 := Unitary.coe_mul_star_self C.K_hermitian.eigenvectorUnitary
  have hU' : Uᴴ*U=1 := Unitary.coe_star_mul_self C.K_hermitian.eigenvectorUnitary
  change (⟪ψ,act (U*D*Uᴴ) ψ⟫_ℂ).re=_
  rw [←conjugateGram_inner U hU ψ (act (U*D*Uᴴ) ψ),act_mul,
    ←Matrix.mul_assoc,←Matrix.mul_assoc,hU',Matrix.one_mul,←act_mul]
  exact actual_diagonal_expectation d (act Uᴴ ψ)

theorem original_actual_rail_expectation (C : ClockSpec ι) (P : ℝ) (ψ : Guide ι) :
    measuredExpectation (C.railInGuide P).toEuclideanLin ψ =
      ∑ i,finiteLeverWeights C ψ i*railCost C.inertia C.rateCap (P-C.K_hermitian.eigenvalues i) :=
  rail_spectral_expectation C (fun i=>railCost C.inertia C.rateCap (P-C.K_hermitian.eigenvalues i)) ψ

theorem original_actual_lever_expectation (C : ClockSpec ι) (ψ : Guide ι) :
    measuredExpectation C.K.toEuclideanLin ψ=∑ i,finiteLeverWeights C ψ i*C.K_hermitian.eigenvalues i := by
  have h : C.K =
      (C.K_hermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i=>(C.K_hermitian.eigenvalues i : ℂ)) *
      (C.K_hermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := C.K_hermitian.spectral_theorem
  conv_lhs => rw [h]
  exact rail_spectral_expectation C C.K_hermitian.eigenvalues ψ

omit [DecidableEq ι] in
private theorem finite_weighted_sqrt (w a : ι→ℝ) (hw : ∀ i,0≤w i) (ha : ∀ i,0≤a i)
    (h₁ : (∑ i,w i)=1) :
    ∑ i,w i*Real.sqrt (a i) ≤ Real.sqrt (∑ i,w i*a i) := by
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hw (fun i=>mul_nonneg (hw i) (ha i))
  rw [h₁,Real.sqrt_one,one_mul] at h
  refine le_trans ?_ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.sqrt_mul (hw i),←mul_assoc,Real.mul_self_sqrt (hw i)]

def absoluteChargeDeviation (C : ClockSpec ι) (P : ℝ) (ψ : Guide ι) : ℝ :=
  ∑ i, finiteLeverWeights C ψ i*|P-C.K_hermitian.eigenvalues i|

theorem original_actual_rail_charge_deviation
    (C : ClockSpec ι) (P : ℝ) (ψ : Guide ι) (hu : ‖ψ‖=1) :
    |P-measuredExpectation C.K.toEuclideanLin ψ|≤absoluteChargeDeviation C P ψ ∧
    absoluteChargeDeviation C P ψ≤
      Real.sqrt (2*C.inertia*measuredExpectation (C.railInGuide P).toEuclideanLin ψ)+
        measuredExpectation (C.railInGuide P).toEuclideanLin ψ/C.rateCap := by
  let w := finiteLeverWeights C ψ
  let D (i : ι) := P-C.K_hermitian.eigenvalues i
  let a (i : ι) := railCost C.inertia C.rateCap (D i)
  have hw₀ : ∀ i,0≤w i := finite_lever_weights_nonnegative C ψ
  have hw₁ : ∑ i,w i=1 := by
    change (∑ i,finiteLeverWeights C ψ i)=1
    rw [finite_lever_weights_mass,hu,one_pow]
  have ha₀ (i : ι) : 0≤a i := railCost_nonnegative _ _ _ C.inertia_pos
  have hs : P-measuredExpectation C.K.toEuclideanLin ψ=∑ i,w i*D i := by
    rw [original_actual_lever_expectation]
    change P-(∑ i,w i*C.K_hermitian.eigenvalues i)=_
    simp only [D,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hw₁,one_mul]
  refine ⟨?_,?_⟩
  · rw [hs]
    unfold absoluteChargeDeviation
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun i _=>by rw [abs_mul,abs_of_nonneg (hw₀ i)])
  · rw [original_actual_rail_expectation]
    change (∑ i,w i*|D i|)≤Real.sqrt (2*C.inertia*(∑ i,w i*a i))+(∑ i,w i*a i)/C.rateCap
    calc
      _ ≤ ∑ i,w i*(Real.sqrt (2*C.inertia*a i)+a i/C.rateCap) :=
        Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left
          (railCost_abs_residual C.inertia C.rateCap (D i) C.inertia_pos C.rateCap_pos) (hw₀ i))
      _ = (∑ i,w i*Real.sqrt (2*C.inertia*a i))+(∑ i,w i*a i)/C.rateCap := by
        simp only [mul_add,Finset.sum_add_distrib,mul_div_assoc,Finset.sum_div]
      _ ≤ _ := by
        apply add_le_add_left
        have h := finite_weighted_sqrt w (fun i=>2*C.inertia*a i) hw₀
          (fun i=>mul_nonneg (mul_nonneg (by norm_num) C.inertia_pos.le) (ha₀ i)) hw₁
        have hsum : (∑ i,w i*(2*C.inertia*a i))=2*C.inertia*(∑ i,w i*a i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _=>by ring)
        rwa [hsum] at h

theorem original_actual_rail_is_nonnegative (C : ClockSpec ι) (P : ℝ) (ψ : Guide ι) :
    0≤measuredExpectation (C.railInGuide P).toEuclideanLin ψ := by
  rw [original_actual_rail_expectation]
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (finite_lever_weights_nonnegative C ψ i)
    (railCost_nonnegative _ _ _ C.inertia_pos))

#print axioms finite_lever_weights_mass
#print axioms original_actual_rail_expectation
#print axioms original_actual_lever_expectation
#print axioms original_actual_rail_charge_deviation
#print axioms original_actual_rail_is_nonnegative
end SAQG.Quantum.Section07
