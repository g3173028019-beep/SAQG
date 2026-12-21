import Quantum.RailLegendre
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Finite noncommuting guide branch of cg:H. The lever K alone is
diagonalized to define its functional calculus. The actual guide energy Hg
is added as a full matrix before taking the unitary exponential. -/

open scoped BigOperators Matrix ENNReal Topology
open MeasureTheory Filter Complex Matrix NormedSpace WithLp
noncomputable section
set_option maxHeartbeats 900000
namespace SAQG.Quantum.MatrixClock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Guide (ι : Type*) [Fintype ι] := EuclideanSpace ℂ ι
abbrev Wave (ι : Type*) [Fintype ι] := Lp (Guide ι) 2 (volume : Measure ℝ)

/-- The spectral resolution of K is fixed once, independent of charge.
There is no assumption that Hg has this eigenbasis. -/
structure ClockSpec (ι : Type*) [Fintype ι] where
  inertia : ℝ
  rateCap : ℝ
  restEnergy : ℝ
  Hg : Matrix ι ι ℂ
  K : Matrix ι ι ℂ
  Hg_hermitian : Hg.IsHermitian
  K_hermitian : K.IsHermitian
  inertia_pos : 0 < inertia
  rateCap_pos : 0 < rateCap

/-- Real symmetric guides embed without imposing a commutation constraint. -/
def ClockSpec.ofReal (I nu Er : ℝ) (hI : 0 < I) (hn : 0 < nu)
    (H K : Matrix ι ι ℝ) (hH : H.IsSymm) (hK : K.IsSymm) : ClockSpec ι :=
  ⟨I,nu,Er,H.map Complex.ofReal,K.map Complex.ofReal,
    (Matrix.isHermitian_iff_isSymm.mpr hH).map Complex.ofReal
      (fun a => by simp),
    (Matrix.isHermitian_iff_isSymm.mpr hK).map Complex.ofReal
      (fun a => by simp),hI,hn⟩

def ClockSpec.railInGuide (C : ClockSpec ι) (P : ℝ) : Matrix ι ι ℂ :=
  let U : Matrix ι ι ℂ := C.K_hermitian.eigenvectorUnitary
  U * diagonal (fun i => ((railCost C.inertia C.rateCap
    (P-C.K_hermitian.eigenvalues i) : ℝ) : ℂ)) * Uᴴ

theorem ClockSpec.railInGuide_hermitian (C : ClockSpec ι) (P : ℝ) :
    (C.railInGuide P).IsHermitian := by
  unfold ClockSpec.railInGuide
  apply Matrix.isHermitian_mul_mul_conjTranspose
  rw [Matrix.isHermitian_diagonal_iff]
  intro i
  exact isSelfAdjoint_iff.mpr (Complex.conj_ofReal _)

theorem ClockSpec.railInGuide_continuous (C : ClockSpec ι) :
    Continuous C.railInGuide := by
  unfold ClockSpec.railInGuide railCost
  fun_prop

/-- The only commutation used is that of a scalar function of K with K
itself; not that of K with the unperturbed guide Hamiltonian. -/
theorem ClockSpec.rail_commutes_K (C : ClockSpec ι) (P : ℝ) : Commute (C.railInGuide P) C.K := by
  let U : Matrix ι ι ℂ := C.K_hermitian.eigenvectorUnitary
  let d := fun i => (C.K_hermitian.eigenvalues i : ℂ)
  let c := fun i => ((railCost C.inertia C.rateCap
    (P-C.K_hermitian.eigenvalues i) : ℝ) : ℂ)
  have hK : C.K = U * diagonal d * Uᴴ := C.K_hermitian.spectral_theorem
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self C.K_hermitian.eigenvectorUnitary
  have hD : diagonal c * diagonal d = diagonal d * diagonal c := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  change Commute (U * diagonal c * Uᴴ) C.K
  rw [hK]
  change (U * diagonal c * Uᴴ) * (U * diagonal d * Uᴴ) =
    (U * diagonal d * Uᴴ) * (U * diagonal c * Uᴴ)
  calc
    _ = U * (diagonal c * (Uᴴ*U) * diagonal d) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal d * (Uᴴ*U) * diagonal c) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_one,hD]
    _ = _ := by simp only [Matrix.mul_assoc]

def ClockSpec.energy (C : ClockSpec ι) (omega P : ℝ) : Matrix ι ι ℂ :=
  C.Hg + C.railInGuide P + ((C.restEnergy-P*omega : ℝ):ℂ) • 1

theorem ClockSpec.energy_hermitian (C : ClockSpec ι) (omega P : ℝ) :
    (C.energy omega P).IsHermitian := by
  unfold ClockSpec.energy
  apply (C.Hg_hermitian.add (C.railInGuide_hermitian P)).add
  apply Matrix.isHermitian_one.smul
  simp [isSelfAdjoint_iff]

theorem ClockSpec.energy_continuous (C : ClockSpec ι) (omega : ℝ) :
    Continuous (C.energy omega) := by
  unfold ClockSpec.energy
  exact (continuous_const.add C.railInGuide_continuous).add (by fun_prop)

/-- Abstract finite Hermitian dispersion, specialized to energy above. -/
def phase (E : ℝ → Matrix ι ι ℂ) (t P : ℝ) : Matrix ι ι ℂ :=
  exp (((-I)*(t:ℂ)) • E P)

private theorem matrix_exp_scalar (c : ℂ) :
    exp (c • (1 : Matrix ι ι ℂ)) = Complex.exp c • 1 := by
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
    ← Matrix.diagonal_smul]
  congr 1
  funext i
  simp [← Complex.exp_eq_exp_ℂ]

/-- A scalar received return retains its exact charge phase even when
the quiet operator includes two noncommuting guide observables. -/
theorem ClockSpec.selected_charge_phase (C : ClockSpec ι) (omega t P : ℝ) :
    phase (C.energy omega) t P =
      Complex.exp (I * ((P*t*omega:ℝ):ℂ)) • phase (C.energy 0) t P := by
  let e : Matrix ι ι ℂ := ((-I)*(t:ℂ)) • C.energy 0 P
  let c : ℂ := I * ((P*t*omega:ℝ):ℂ)
  have he : C.energy omega P = C.energy 0 P - ((P*omega:ℝ):ℂ) • 1 := by
    simp only [ClockSpec.energy, mul_zero, sub_zero, Complex.ofReal_sub, sub_smul]
    abel
  have hb : ((-I)*(t:ℂ)) • C.energy omega P = c • 1+e := by
    rw [he,smul_sub,smul_smul]
    have hr : ((-I)*(t:ℂ))*((P*omega:ℝ):ℂ) = -c := by
      unfold c
      push_cast
      ring
    rw [hr,neg_smul,sub_neg_eq_add,add_comm]
  change exp (((-I)*(t:ℂ)) • C.energy omega P) = Complex.exp c • exp e
  rw [hb, Matrix.exp_add_of_commute _ _ ((Commute.one_left e).smul_left c),
    matrix_exp_scalar,Matrix.smul_mul,Matrix.one_mul]

theorem phase_isUnitary (E : ℝ → Matrix ι ι ℂ) (hE : ∀ P, (E P).IsHermitian)
    (t P : ℝ) : phase E t P ∈ Matrix.unitaryGroup ι ℂ := by
  let B : Matrix ι ι ℂ := ((-I)*(t:ℂ)) • E P
  have hs := (hE P).isSelfAdjoint.smul_mem_skewAdjoint
    (r := (-I)*(t:ℂ)) (by simp [skewAdjoint.mem_iff, Complex.conj_I])
  have he : Bᴴ = -B := skewAdjoint.mem_iff.mp hs
  rw [Matrix.mem_unitaryGroup_iff]
  change exp B * (exp B)ᴴ = 1
  rw [← Matrix.exp_conjTranspose,he,Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))

theorem phase_add (E : ℝ → Matrix ι ι ℂ) (t s P : ℝ) :
    phase E (t+s) P = phase E t P * phase E s P := by
  unfold phase
  have h : ((-I)*((t+s:ℝ):ℂ)) • E P =
      (((-I)*(t:ℂ)) • E P) + (((-I)*(s:ℂ)) • E P) := by
    rw [Complex.ofReal_add,mul_add,add_smul]
  rw [h,Matrix.exp_add_of_commute]
  exact (((Commute.refl (E P)).smul_left ((-I)*(t:ℂ))).smul_right ((-I)*(s:ℂ)))

@[simp] theorem phase_zero (E : ℝ → Matrix ι ι ℂ) (P : ℝ) :
    phase E 0 P = 1 := by simp [phase]

theorem phase_continuous_in_time (E : ℝ → Matrix ι ι ℂ) (P : ℝ) :
    Continuous (fun t => phase E t P) := by
  unfold phase
  open scoped Matrix.Norms.Operator in
  exact exp_continuous.comp (by fun_prop)

theorem phase_continuous_in_momentum (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E) (t : ℝ) :
    Continuous (phase E t) := by
  unfold phase
  open scoped Matrix.Norms.Operator in
  exact exp_continuous.comp ((continuous_const : Continuous (fun _ : ℝ => (-I)*(t:ℂ))).smul hE)

def act (U : Matrix ι ι ℂ) (v : Guide ι) : Guide ι := U.toEuclideanLin v

theorem act_mul (U V : Matrix ι ι ℂ) (v : Guide ι) :
    act U (act V v) = act (U*V) v := by
  change toLp 2 (U *ᵥ (V *ᵥ ofLp v)) = toLp 2 ((U*V) *ᵥ ofLp v)
  rw [Matrix.mulVec_mulVec]

@[simp] theorem act_one (v : Guide ι) : act 1 v = v := by
  change toLp 2 ((1 : Matrix ι ι ℂ) *ᵥ ofLp v) = v
  rw [Matrix.one_mulVec, toLp_ofLp]

theorem act_preserves_norm (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (v : Guide ι) : ‖act U v‖ = ‖v‖ := by
  have h : inner ℂ (act U v) (act U v) = inner ℂ v v := by
    change inner ℂ (U.toEuclideanLin v) (U.toEuclideanLin v) = _
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change inner ℂ v (act Uᴴ (act U v)) = _
    rw [act_mul]
    have hu : Uᴴ*U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    rw [hu,act_one]
  have hsq : ‖act U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    apply Complex.ofReal_injective
    push_cast
    exact h
  simpa only [abs_of_nonneg (norm_nonneg _)] using (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq

theorem act_continuous {X : Type*} [TopologicalSpace X] (U : X → Matrix ι ι ℂ)
    (v : X → Guide ι) (hU : Continuous U) (hv : Continuous v) :
    Continuous fun x => act (U x) (v x) := by
  change Continuous fun x => toLp 2 (U x *ᵥ ofLp (v x))
  exact (PiLp.continuous_toLp 2 _).comp (hU.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp hv))

theorem momentum_act_measurable (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E) (t : ℝ)
    (f : Wave ι) : AEStronglyMeasurable (fun P : ℝ => act (phase E t P) (f P)) volume := by
  let G : ℝ × Guide ι → Guide ι := fun p => act (phase E t p.1) p.2
  have hG : Continuous G :=
    act_continuous (fun p : ℝ × Guide ι => phase E t p.1) Prod.snd
      ((phase_continuous_in_momentum E hE t).comp continuous_fst) continuous_snd
  have h0 : AEStronglyMeasurable (fun P : ℝ => P) (volume : Measure ℝ) :=
    (continuous_id : Continuous (@id ℝ)).aestronglyMeasurable
  have hv : AEStronglyMeasurable (fun P : ℝ => f P) (volume : Measure ℝ) :=
    Lp.aestronglyMeasurable f
  have hb : AEStronglyMeasurable (fun P : ℝ => (P,f P)) (volume : Measure ℝ) := h0.prodMk hv
  exact hG.comp_aestronglyMeasurable (g := G) (f := fun P : ℝ => (P,f P)) hb

theorem phase_mem (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (t : ℝ) (f : Wave ι) :
    MemLp (fun P => act (phase E t P) (f P)) 2 volume := by
  apply (memLp_congr_norm (momentum_act_measurable E hE t f)
    (Lp.aestronglyMeasurable f) ?_).2 (Lp.memLp f)
  exact Eventually.of_forall (fun P => act_preserves_norm _ (phase_isUnitary E hH t P) _)

def step (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (t : ℝ) (f : Wave ι) : Wave ι :=
  (phase_mem E hE hH t f).toLp (fun P => act (phase E t P) (f P))

theorem step_ae (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (t : ℝ) (f : Wave ι) :
    ⇑(step E hE hH t f) =ᵐ[volume] fun P => act (phase E t P) (f P) :=
  (phase_mem E hE hH t f).coeFn_toLp

theorem step_group (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (t s : ℝ) (f : Wave ι) :
    step E hE hH t (step E hE hH s f) = step E hE hH (t+s) f := by
  apply Lp.ext
  filter_upwards [step_ae E hE hH t (step E hE hH s f),
    step_ae E hE hH s f,step_ae E hE hH (t+s) f] with P h1 h2 h3
  rw [h1,h2,h3,phase_add,act_mul]

theorem step_zero (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (f : Wave ι) :
    step E hE hH 0 f = f := by
  apply Lp.ext
  filter_upwards [step_ae E hE hH 0 f] with P h
  simpa using h

theorem step_norm (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (t : ℝ) (f : Wave ι) : ‖step E hE hH t f‖ = ‖f‖ := by
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [step_ae E hE hH t f] with P h
  rw [h, act_preserves_norm _ (phase_isUnitary E hH t P)]

def unitary (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (t : ℝ) : Wave ι ≃ₗᵢ[ℂ] Wave ι where
  toFun := step E hE hH t
  invFun := step E hE hH (-t)
  left_inv f := by rw [step_group, neg_add_cancel, step_zero]
  right_inv f := by rw [step_group, add_neg_cancel, step_zero]
  map_add' f g := by
    apply Lp.ext
    filter_upwards [step_ae E hE hH t (f+g), step_ae E hE hH t f, step_ae E hE hH t g,
      Lp.coeFn_add f g, Lp.coeFn_add (step E hE hH t f) (step E hE hH t g)] with P h1 h2 h3 h4 h5
    rw [h1,h5]
    change act (phase E t P) ((f+g) P) = step E hE hH t f P + step E hE hH t g P
    rw [h2,h3,h4]
    exact (phase E t P).toEuclideanLin.map_add _ _
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [step_ae E hE hH t (c • f), step_ae E hE hH t f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (step E hE hH t f)] with P h1 h2 h3 h4
    rw [h1]
    change act (phase E t P) ((c • f) P) = (c • step E hE hH t f) P
    rw [h4]
    change act (phase E t P) ((c • f) P) = c • step E hE hH t f P
    rw [h2,h3]
    exact (phase E t P).toEuclideanLin.map_smul c _
  norm_map' := step_norm E hE hH t


omit [DecidableEq ι] in
private theorem wave_sq_norm (f : Wave ι) : ‖f‖^2 = ∫ P, ‖f P‖^2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) f
  rw [MeasureTheory.L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  exact (by
    rw [← integral_complex_ofReal]
    push_cast
    exact h.symm)

private theorem step_dist_sq (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (t u : ℝ) (f : Wave ι) :
    (dist (step E hE hH t f) (step E hE hH u f))^2 =
      ∫ P, ‖act (phase E t P) (f P)-act (phase E u P) (f P)‖^2 := by
  rw [dist_eq_norm, wave_sq_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (step E hE hH t f) (step E hE hH u f),
    step_ae E hE hH t f,step_ae E hE hH u f] with P h h1 h2
  rw [h]
  change ‖step E hE hH t f P - step E hE hH u f P‖^2 = _
  rw [h1,h2]

theorem step_strong (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (f : Wave ι) :
    Continuous (fun t => step E hE hH t f) := by
  apply continuous_iff_seqContinuous.mpr
  intro t u ht
  let G := fun n : ℕ => fun P : ℝ =>
    ‖act (phase E (t n) P) (f P)-act (phase E u P) (f P)‖^2
  have hm : ∀ n, AEStronglyMeasurable (G n) volume := by
    intro n
    exact ((momentum_act_measurable E hE (t n) f).sub
      (momentum_act_measurable E hE u f)).norm.pow 2
  have hb : Integrable (fun P => 4*‖f P‖^2) := ((Lp.memLp f :
    MemLp (fun x => f x) 2 volume).norm.integrable_sq).const_mul 4
  have hbound : ∀ n, ∀ᵐ P ∂volume, ‖G n P‖ ≤ 4*‖f P‖^2 := by
    intro n
    filter_upwards [] with P
    have h := norm_sub_le (act (phase E (t n) P) (f P)) (act (phase E u P) (f P))
    rw [act_preserves_norm _ (phase_isUnitary E hH (t n) P),
      act_preserves_norm _ (phase_isUnitary E hH u P)] at h
    dsimp only [G]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (f P),
      norm_nonneg (act (phase E (t n) P) (f P)-act (phase E u P) (f P))]
  have hlim : ∀ᵐ P ∂volume, Tendsto (fun n => G n P) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [] with P
    have hc : Continuous (fun t => act (phase E t P) (f P)) :=
      act_continuous _ _ (phase_continuous_in_time E P) continuous_const
    have h := (hc.continuousAt.tendsto.comp ht).sub_const (act (phase E u P) (f P))
    simpa [G] using h.norm.pow 2
  have d := tendsto_integral_of_dominated_convergence (fun P => 4*‖f P‖^2)
    hm hb hbound hlim
  simp only [integral_zero] at d
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 d (ε^2) (sq_pos_of_pos hε)
  refine ⟨N,fun n hn => ?_⟩
  have hq := hN n hn
  change dist (∫ P, G n P) 0 < ε^2 at hq
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),
    ← step_dist_sq E hE hH] at hq
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hq

def ClockSpec.evolution (C : ClockSpec ι) (omega t : ℝ) : Wave ι ≃ₗᵢ[ℂ] Wave ι :=
  unitary (C.energy omega) (C.energy_continuous omega) (C.energy_hermitian omega) t

theorem ClockSpec.evolution_group (C : ClockSpec ι) (omega t s : ℝ) (f : Wave ι) :
    C.evolution omega t (C.evolution omega s f) = C.evolution omega (t+s) f :=
  step_group _ (C.energy_continuous omega) (C.energy_hermitian omega) t s f

theorem ClockSpec.evolution_strong (C : ClockSpec ι) (omega : ℝ) (f : Wave ι) :
    Continuous (fun t => C.evolution omega t f) :=
  step_strong _ (C.energy_continuous omega) (C.energy_hermitian omega) f

#print axioms ClockSpec.railInGuide_hermitian
#print axioms phase_isUnitary
#print axioms ClockSpec.selected_charge_phase
#print axioms unitary
#print axioms ClockSpec.evolution_group
#print axioms ClockSpec.evolution_strong
end SAQG.Quantum.MatrixClock
