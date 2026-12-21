import Quantum.MatrixClock
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! Exact natural domain and unbounded Hamiltonian of the long manuscript's
noncompact finite-matrix clock. This uses the already constructed evolution
and puts no commutation condition on the two guide observables. -/

open MeasureTheory Filter Set Complex Matrix NormedSpace WithLp
open scoped BigOperators Matrix ENNReal Topology Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1000000
namespace SAQG.Quantum.MatrixClockGenerator
open SAQG.Quantum.MatrixClock
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem act_add (A B : Matrix ι ι ℂ) (v : Guide ι) :
    act (A+B) v = act A v + act B v := by
  change toLp 2 ((A+B) *ᵥ ofLp v) = toLp 2 (A *ᵥ ofLp v) + toLp 2 (B *ᵥ ofLp v)
  rw [Matrix.add_mulVec]
  rfl

private theorem act_smul (a : ℂ) (A : Matrix ι ι ℂ) (v : Guide ι) :
    act (a • A) v = a • act A v := by
  change toLp 2 ((a • A) *ᵥ ofLp v) = a • toLp 2 (A *ᵥ ofLp v)
  rw [Matrix.smul_mulVec]
  rfl

private theorem act_hermitian (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (v w : Guide ι) :
    inner ℂ (act A v) w = inner ℂ v (act A w) := by
  change inner ℂ (A.toEuclideanLin v) w = inner ℂ v (A.toEuclideanLin w)
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]

theorem aestronglyMeasurable_act (A : ℝ → Matrix ι ι ℂ) (hA : Continuous A) (f : Wave ι) :
    AEStronglyMeasurable (fun P => act (A P) (f P)) volume := by
  let G : ℝ × Guide ι → Guide ι := fun p => act (A p.1) p.2
  have hG : Continuous G := act_continuous (fun p : ℝ × Guide ι => A p.1) Prod.snd
      (hA.comp continuous_fst) continuous_snd
  have h0 : AEStronglyMeasurable (fun P : ℝ => P) (volume : Measure ℝ) :=
    (continuous_id : Continuous (@id ℝ)).aestronglyMeasurable
  exact hG.comp_aestronglyMeasurable (g := G) (f := fun P : ℝ => (P,f P))
    (h0.prodMk (Lp.aestronglyMeasurable f))

/-- The energy domain is the exact, generally proper, square-integrability domain. -/
def Domain (E : ℝ → Matrix ι ι ℂ) (f : Wave ι) : Prop :=
  MemLp (fun P => act (E P) (f P)) 2 volume

def hamiltonian (E : ℝ → Matrix ι ι ℂ) (f : Wave ι) (hf : Domain E f) : Wave ι :=
  hf.toLp (fun P => act (E P) (f P))

theorem hamiltonian_ae (E : ℝ → Matrix ι ι ℂ) (f : Wave ι) (hf : Domain E f) :
    ⇑(hamiltonian E f hf) =ᵐ[volume] fun P => act (E P) (f P) := hf.coeFn_toLp

theorem hamiltonian_symmetric (E : ℝ → Matrix ι ι ℂ) (hH : ∀ P, (E P).IsHermitian)
    (f g : Wave ι) (hf : Domain E f) (hg : Domain E g) :
    inner ℂ (hamiltonian E f hf) g = inner ℂ f (hamiltonian E g hg) := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hamiltonian_ae E f hf,hamiltonian_ae E g hg] with P h1 h2
  rw [h1,h2,act_hermitian _ (hH P)]

def shift (A : Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ :=
  A + ((s:ℂ)*I) • 1

theorem shift_act (A : Matrix ι ι ℂ) (s : ℝ) (v : Guide ι) :
    act (shift A s) v = act A v + ((s:ℂ)*I) • v := by
  rw [shift,act_add,act_smul,act_one]

/-- Pythagoras for shifts by ±i. The cross terms cancel by Hermiticity. -/
theorem shift_norm_sq (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (s : ℝ) (hs : s^2=1) (v : Guide ι) :
    ‖act (shift A s) v‖^2 = ‖act A v‖^2+‖v‖^2 := by
  let c : ℂ := (s:ℂ)*I
  have hc : (starRingEnd ℂ) c = -c := by simp [c,Complex.conj_I,mul_neg]
  have hn : ‖c‖ = 1 := by
    have habs : |s| = 1 := by
      apply le_antisymm
      · exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num) (by rw [sq_abs,hs,one_pow])
      · exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (abs_nonneg _) (by rw [sq_abs,hs,one_pow])
    simpa [c,norm_mul,Complex.norm_real,Real.norm_eq_abs] using habs

  have hHerm := act_hermitian A hA v v
  have hc' : (-c)*c=1 := calc
    _ = (starRingEnd ℂ) c * c := by rw [hc]
    _ = c * (starRingEnd ℂ) c := mul_comm _ _
    _ = (‖c‖ : ℂ)^2 := Complex.mul_conj' c
    _ = 1 := by simp [hn]
  apply Complex.ofReal_injective
  push_cast
  have hi (x : Guide ι) : inner ℂ x x = (Complex.ofReal ‖x‖)^2 :=
    inner_self_eq_norm_sq_to_K (𝕜:=ℂ) x
  rw [← hi (act (shift A s) v), shift_act]
  change inner ℂ (act A v+c • v) (act A v+c • v) = _
  simp only [inner_add_left,inner_add_right,inner_smul_right,inner_smul_left,hHerm,hc]
  rw [hi (act A v),hi v]
  linear_combination (Complex.ofReal ‖v‖)^2 * hc'

theorem shift_norm_bound (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (s : ℝ) (hs : s^2=1) (v : Guide ι) :
    ‖v‖ ≤ ‖act (shift A s) v‖ ∧ ‖act A v‖ ≤ ‖act (shift A s) v‖ := by
  constructor <;> apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _) <;>
    rw [shift_norm_sq _ hA _ hs] <;> nlinarith [sq_nonneg ‖act A v‖,sq_nonneg ‖v‖]

theorem shift_isUnit (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (s : ℝ) (hs : s^2=1) :
    IsUnit (shift A s) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  apply (injective_iff_map_eq_zero (shift A s).mulVecLin).2
  intro v hv
  have hz : act (shift A s) (toLp 2 v) = 0 := by
    change toLp 2 ((shift A s) *ᵥ v) = 0
    change (shift A s) *ᵥ v = 0 at hv
    simp [hv]
  have h := (shift_norm_bound A hA s hs (toLp 2 v)).1
  rw [hz,norm_zero,norm_le_zero_iff] at h
  exact (WithLp.toLp_injective 2) (h.trans (WithLp.toLp_zero 2).symm)

theorem shift_inverse_continuous (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (s : ℝ) (hs : s^2=1) :
    Continuous fun P => (shift (E P) s)⁻¹ := by
  have h1 : Continuous (fun P => shift (E P) s) := hE.add continuous_const
  apply continuous_iff_continuousAt.mpr
  intro P
  have hdet : (shift (E P) s).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (shift_isUnit _ (hH P) _ hs))
  have hinv : ContinuousAt Ring.inverse (shift (E P) s).det := by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet
  exact (continuousAt_matrix_inv _ hinv).comp (f := fun Q => shift (E Q) s) (x := P) h1.continuousAt

theorem shift_act_inverse (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (s : ℝ) (hs : s^2=1)
    (v : Guide ι) : act (shift A s) (act (shift A s)⁻¹ v) = v := by
  rw [act_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (shift_isUnit A hA s hs)),act_one]

/-- The exact inverse is a measurable pointwise matrix operation, with
both the inverse and its energy-weighted action bounded by one. -/
theorem shift_inverse_bounds (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (s : ℝ) (hs : s^2=1) (v : Guide ι) :
    ‖act (shift A s)⁻¹ v‖ ≤ ‖v‖ ∧ ‖act A (act (shift A s)⁻¹ v)‖ ≤ ‖v‖ := by
  have hk := shift_norm_bound A hA s hs (act (shift A s)⁻¹ v)
  simpa only [shift_act_inverse A hA s hs] using hk

/-- Both actual imaginary resolvents are onto the full L² Hilbert space. -/
theorem hamiltonian_resolvent_surjective (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (s : ℝ) (hs : s^2=1) (g : Wave ι) :
    ∃ f : Wave ι, ∃ hf : Domain E f,
      hamiltonian E f hf + ((s:ℂ)*I) • f = g := by
  let R := fun P => (shift (E P) s)⁻¹
  let F := fun P : ℝ => act (R P) (g P)
  have hF : MemLp F 2 volume := by
    apply (Lp.memLp g).of_le (aestronglyMeasurable_act R
      (shift_inverse_continuous E hE hH s hs) g)
    exact Eventually.of_forall fun P => (shift_inverse_bounds (E P) (hH P) s hs (g P)).1
  let f := hF.toLp F
  have hf : Domain E f := by
    apply (Lp.memLp g).of_le (aestronglyMeasurable_act E hE f)
    filter_upwards [hF.coeFn_toLp] with P hfP
    change ‖act (E P) (f P)‖ ≤ ‖g P‖
    change f P = F P at hfP
    rw [hfP]
    exact (shift_inverse_bounds (E P) (hH P) s hs (g P)).2
  refine ⟨f,hf,?_⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (hamiltonian E f hf) (((s:ℂ)*I) • f),
    Lp.coeFn_smul ((s:ℂ)*I) f, hF.coeFn_toLp, hamiltonian_ae E f hf] with P h1 h2 h3 h4
  rw [h1]
  change (hamiltonian E f hf) P + ((((s:ℂ)*I) • f) : Wave ι) P = _
  rw [h2,h4]
  change act (E P) (f P) + ((s:ℂ)*I) • f P = _
  rw [← shift_act]
  change f P = F P at h3
  rw [h3]
  exact shift_act_inverse (E P) (hH P) s hs (g P)

theorem hamiltonian_maximal_adjoint (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (y z : Wave ι)
    (h : ∀ x (hx : Domain E x), inner ℂ (hamiltonian E x hx) y = inner ℂ x z) :
    ∃ hy : Domain E y, hamiltonian E y hy = z := by
  obtain ⟨f,hf,hfz⟩ := hamiltonian_resolvent_surjective E hE hH (-1) (by norm_num) (z-I • y)
  push_cast at hfz
  rw [neg_mul,one_mul,neg_smul,← sub_eq_add_neg] at hfz
  obtain ⟨x,hx,hx'⟩ := hamiltonian_resolvent_surjective E hE hH 1 (by norm_num) (y-f)
  simp only [Complex.ofReal_one,one_mul] at hx'
  have HE : ∀ x (hx : Domain E x), inner ℂ (hamiltonian E x hx+I • x) y =
        inner ℂ (hamiltonian E x hx+I • x) f := by
    intro w hw
    rw [inner_add_left,inner_smul_left,inner_add_left,inner_smul_left,
      h w hw,hamiltonian_symmetric E hH w f hw hf]
    have hh := congrArg (inner ℂ w) hfz
    simp only [inner_sub_right,inner_smul_right] at hh
    rw [show (starRingEnd ℂ) I = -I from Complex.conj_I]
    linear_combination -hh
  have hzero : inner ℂ (y-f) (y-f) = 0 := by
    rw [inner_sub_right]
    have hh := HE x hx
    rw [hx'] at hh
    rw [hh,sub_self]
  have hYF : y = f := sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  subst y
  refine ⟨hf, ?_⟩
  simpa using congrArg (fun a : Wave ι => a + I • f) hfz

#print axioms hamiltonian_symmetric
#print axioms shift_inverse_bounds
#print axioms hamiltonian_resolvent_surjective
#print axioms hamiltonian_maximal_adjoint

private def evalMap (v : Guide ι) : Matrix ι ι ℂ →L[ℝ] Guide ι :=
  ({ toFun := fun A => act A v
     map_add' := fun A B => act_add A B v
     map_smul' := fun a A => by
       change act (a • A) v = a • act A v
       rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a A, act_smul,
         ← RCLike.real_smul_eq_coe_smul (K := ℂ)] } :
      Matrix ι ι ℂ →ₗ[ℝ] Guide ι).toContinuousLinearMap

/-- Derivative at every real time; no momentum-dependent eigenbases are used. -/
theorem phase_act_hasDerivAt (E : ℝ → Matrix ι ι ℂ) (P t : ℝ) (v : Guide ι) :
    HasDerivAt (fun τ : ℝ => act (phase E τ P) v)
      (act (phase E t P) ((-I) • act (E P) v)) t := by
  let A : Matrix ι ι ℂ := (-I) • E P
  have he (x : ℝ) : exp (x • A) = phase E x P := by
    unfold A phase
    congr 1
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul]
    exact congrArg (fun z : ℂ => z • E P) (mul_comm _ _)
  have hD₀ : HasDerivAt (fun u : ℝ => exp (u • A)) (exp (t • A)*A) t :=
    hasDerivAt_exp_smul_const A t
  have hD : HasDerivAt (fun u : ℝ => phase E u P) (phase E t P*A) t := by
    simpa only [he] using hD₀
  have hb := (evalMap v).hasFDerivAt.comp_hasDerivAt t hD
  change HasDerivAt (fun τ : ℝ => act (phase E τ P) v)
    (act (phase E t P*A) v) t at hb
  rw [← act_mul,show act A v = (-I) • act (E P) v from act_smul _ _ _] at hb
  exact hb

theorem phase_act_chord_le (E : ℝ → Matrix ι ι ℂ)
    (hH : ∀ P, (E P).IsHermitian) (P t : ℝ) (v : Guide ι) :
    ‖act (phase E t P) v-v‖ ≤ |t| *‖act (E P) v‖ := by
  have hB (τ : ℝ) :
      ‖deriv (fun x : ℝ => act (phase E x P) v) τ‖ ≤ ‖act (E P) v‖ := by
    rw [(phase_act_hasDerivAt E P τ v).deriv,
      act_preserves_norm _ (phase_isUnitary E hH τ P),norm_smul]
    simp
  have hD (τ : ℝ) := (phase_act_hasDerivAt E P τ v).differentiableAt
  have hh := (Convex.norm_image_sub_le_of_norm_deriv_le (fun τ _ => hD τ) (fun τ _ => hB τ)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ (0:ℝ)) (mem_univ t))
  simpa only [phase_zero,act_one,sub_zero,Real.norm_eq_abs,mul_comm] using hh

def differencePoint (E : ℝ → Matrix ι ι ℂ) (f : Wave ι) (t P : ℝ) : Guide ι :=
  t⁻¹ • (act (phase E t P) (f P)-f P)

def generatorPoint (E : ℝ → Matrix ι ι ℂ) (f : Wave ι) (P : ℝ) : Guide ι :=
  (-I) • act (E P) (f P)

theorem generatorPoint_norm (E : ℝ → Matrix ι ι ℂ) (f : Wave ι) (P : ℝ) :
    ‖generatorPoint E f P‖ = ‖act (E P) (f P)‖ := by simp [generatorPoint,norm_smul]

theorem differencePoint_le (E : ℝ → Matrix ι ι ℂ)
    (hH : ∀ P, (E P).IsHermitian) (f : Wave ι) (t P : ℝ) :
    ‖differencePoint E f t P‖ ≤ ‖generatorPoint E f P‖ := by
  by_cases ht : t=0
  · simp [ht,differencePoint]
  rw [differencePoint,norm_smul,Real.norm_eq_abs,abs_inv,generatorPoint_norm]
  calc
    _ ≤ |t|⁻¹ * (|t| *‖act (E P) (f P)‖) :=
      mul_le_mul_of_nonneg_left (phase_act_chord_le E hH P t (f P)) (by positivity)
    _ = ‖act (E P) (f P)‖ := by
      rw [← mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr ht),one_mul]

theorem differencePoint_limit (E : ℝ → Matrix ι ι ℂ) (f : Wave ι) (P : ℝ) :
    Tendsto (fun t => differencePoint E f t P) (𝓝[≠] 0) (𝓝 (generatorPoint E f P)) := by
  simpa [differencePoint,generatorPoint] using ((phase_act_hasDerivAt E P 0 (f P)).tendsto_slope_zero)

theorem differencePoint_ae (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (f : Wave ι) (t : ℝ) :
    ⇑(t⁻¹ • (step E hE hH t f-f)) =ᵐ[volume] differencePoint E f t := by
  filter_upwards [Lp.coeFn_smul (t⁻¹ : ℝ) (step E hE hH t f-f),
      Lp.coeFn_sub (step E hE hH t f) f,step_ae E hE hH t f] with P h1 h2 h3
  rw [h1]
  change t⁻¹ • ((step E hE hH t f-f) P) = _
  rw [h2]
  change t⁻¹ • ((step E hE hH t f) P-f P) = _
  rw [h3]
  rfl

theorem skewGenerator_ae (E : ℝ → Matrix ι ι ℂ) (f : Wave ι) (hf : Domain E f) :
    ⇑((-I) • hamiltonian E f hf) =ᵐ[volume] generatorPoint E f := by
  filter_upwards [Lp.coeFn_smul (-I) (hamiltonian E f hf), hamiltonian_ae E f hf] with P h1 h2
  rw [h1]
  change (-I) • hamiltonian E f hf P = _
  rw [h2]
  rfl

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

private theorem slope_dist_sq (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (f : Wave ι) (hf : Domain E f) (t : ℝ) :
    (dist (t⁻¹ • (step E hE hH t f-f)) ((-I) • hamiltonian E f hf))^2 =
      ∫ P, ‖differencePoint E f t P-generatorPoint E f P‖^2 := by
  rw [dist_eq_norm, wave_sq_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (t⁻¹ • (step E hE hH t f-f)) ((-I) • hamiltonian E f hf),
    differencePoint_ae E hE hH f t,skewGenerator_ae E f hf] with P h1 h2 h3
  rw [h1]
  change ‖((t⁻¹ • (step E hE hH t f-f) : Wave ι) P) -
    (((-I) • hamiltonian E f hf : Wave ι) P)‖^2 = _
  rw [h2,h3]

/-- Strong derivative at zero on exactly the actual multiplication domain. -/
theorem step_hasDerivAt (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (f : Wave ι) (hf : Domain E f) :
    HasDerivAt (fun t => step E hE hH t f) ((-I) • hamiltonian E f hf) 0 := by
  let G := fun t : ℝ => fun P : ℝ => ‖differencePoint E f t P-generatorPoint E f P‖^2
  have hgp : MemLp (generatorPoint E f) 2 volume :=
    (memLp_congr_ae (skewGenerator_ae E f hf)).mp (Lp.memLp _)
  have hm : ∀ᶠ t in 𝓝[≠] (0:ℝ), AEStronglyMeasurable (G t) volume :=
    Eventually.of_forall fun t =>
      ((((memLp_congr_ae (differencePoint_ae E hE hH f t)).mp
        (Lp.memLp _)).aestronglyMeasurable.sub hgp.aestronglyMeasurable).norm.pow 2)
  have hb : Integrable (fun P => 4*‖generatorPoint E f P‖^2) := hgp.norm.integrable_sq.const_mul 4
  have hbound : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᵐ P ∂volume,
      ‖G t P‖ ≤ 4*‖generatorPoint E f P‖^2 := by
    apply Eventually.of_forall
    intro t
    apply Eventually.of_forall
    intro P
    have hn := (norm_sub_le (differencePoint E f t P) (generatorPoint E f P)).trans
      (add_le_add_left (differencePoint_le E hH f t P) _)
    dsimp only [G]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith only [hn,norm_nonneg (generatorPoint E f P),
      norm_nonneg (differencePoint E f t P-generatorPoint E f P)]
  have hlim : ∀ᵐ P ∂volume, Tendsto (fun t => G t P) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) :=
    Eventually.of_forall fun P => by
      simpa [G] using ((differencePoint_limit E f P).sub_const (generatorPoint E f P)).norm.pow 2
  have d := tendsto_integral_filter_of_dominated_convergence _ hm hbound hb hlim
  simp only [integral_zero] at d
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,step_zero]
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 d (ε^2) (sq_pos_of_pos hε)] with t ht
  change dist (∫ P, G t P) 0 < ε^2 at ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),
    ← slope_dist_sq E hE hH f hf] at ht
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ht

/-- Every strong derivative is this pointwise multiplier (a.e.). -/
theorem generator_domain_exact (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (f a : Wave ι)
    (h : HasDerivAt (fun t => step E hE hH t f) a 0) :
    ⇑a =ᵐ[volume] generatorPoint E f := by
  let u : ℕ → ℝ := fun n => ((n:ℝ)+1)⁻¹
  have hu : Tendsto u atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa [u,one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)), ?_⟩
    apply Eventually.of_forall
    intro n
    simpa [u] using (show (0:ℝ) < (n:ℝ)+1 by positivity).ne'
  let F : ℕ → Wave ι := fun n => (u n)⁻¹ • (step E hE hH (u n) f-f)
  have hF : Tendsto F atTop (𝓝 a) := by
    simpa [F,step_zero,Function.comp_def] using (h.tendsto_slope_zero.comp hu)
  obtain ⟨subseq,hsubseq,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have hAE : ∀ᵐ P ∂volume, ∀ n, F n P = differencePoint E f (u n) P :=
    ae_all_iff.mpr (fun n => differencePoint_ae E hE hH f (u n))
  filter_upwards [hs,hAE] with P hsk hk
  have he : Tendsto (fun n => F (subseq n) P) atTop (𝓝 (generatorPoint E f P)) := by
    simp_rw [hk]
    exact (differencePoint_limit E f P).comp (hu.comp hsubseq.tendsto_atTop)
  exact tendsto_nhds_unique hsk he

theorem step_differentiable_iff (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (f : Wave ι) :
    DifferentiableAt ℝ (fun t => step E hE hH t f) 0 ↔ Domain E f := by
  constructor
  · intro hf
    have hh := (memLp_congr_ae (generator_domain_exact E hE hH f _ hf.hasDerivAt)).mp (Lp.memLp _)
    exact (memLp_congr_norm hh.aestronglyMeasurable (aestronglyMeasurable_act E hE f)
      (Eventually.of_forall (generatorPoint_norm E f))).mp hh
  · intro hf
    exact (step_hasDerivAt E hE hH f hf).differentiableAt

theorem clock_evolution_hasDerivAt (C : ClockSpec ι) (omega : ℝ) (f : Wave ι)
    (hf : Domain (C.energy omega) f) :
    HasDerivAt (fun t => C.evolution omega t f)
      ((-I) • hamiltonian (C.energy omega) f hf) 0 :=
  step_hasDerivAt _ (C.energy_continuous _) (C.energy_hermitian _) _ hf

theorem clock_evolution_differentiable_iff (C : ClockSpec ι) (omega : ℝ) (f : Wave ι) :
    DifferentiableAt ℝ (fun t => C.evolution omega t f) 0 ↔ Domain (C.energy omega) f :=
  step_differentiable_iff _ (C.energy_continuous _) (C.energy_hermitian _) _

#print axioms phase_act_hasDerivAt
#print axioms step_hasDerivAt
#print axioms step_differentiable_iff
#print axioms clock_evolution_hasDerivAt
#print axioms clock_evolution_differentiable_iff


private def actOperator : Matrix ι ι ℂ →L[ℂ] (Guide ι →L[ℂ] Guide ι) :=
  ({ toFun := fun A => A.toEuclideanLin.toContinuousLinearMap
     map_add' := fun A B => by
       apply ContinuousLinearMap.ext
       intro v
       exact act_add A B v
     map_smul' := fun a A => by
       apply ContinuousLinearMap.ext
       intro v
       exact act_smul a A v } :
     Matrix ι ι ℂ →ₗ[ℂ] (Guide ι →L[ℂ] Guide ι)).toContinuousLinearMap

/-- Compact charge-support vectors lie in the actual natural domain. -/
theorem domain_of_compact (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (f : Wave ι) (K : Set ℝ) (hK : IsCompact K)
    (hS : ∀ᵐ P ∂volume, P ∈ K ∨ f P = 0) : Domain E f := by
  have hn : Continuous (fun P => ‖actOperator (E P)‖) :=
    (actOperator.continuous.comp hE).norm
  obtain ⟨c,hc⟩ := hK.bddAbove_image hn.continuousOn
  apply (Lp.memLp f).of_le_mul (aestronglyMeasurable_act E hE f) (c := c)
  filter_upwards [hS] with P hP
  rcases hP with hP | hz
  · have hOp := (actOperator (E P)).le_opNorm (f P)
    exact hOp.trans (mul_le_mul_of_nonneg_right (hc ⟨P,hP,rfl⟩) (norm_nonneg _))
  · simp [hz,act]

/-- Density in physical L², not merely an algebraic domain inclusion. -/
theorem hamiltonian_domain_dense (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E) :
    Dense {f : Wave ι | Domain E f} := by
  apply (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure ℝ)) (p := 2) (by norm_num)).mono
  intro f hf
  obtain ⟨g,hfg,hg,_⟩ := hf
  apply domain_of_compact E hE f (tsupport g) hg
  filter_upwards [hfg] with P hP
  by_cases h : P ∈ tsupport g
  · exact Or.inl h
  · right
    change f P = g P at hP
    rw [hP]
    exact image_eq_zero_of_notMem_tsupport h

theorem clock_hamiltonian_selfAdjoint_graph (C : ClockSpec ι) (omega : ℝ) :
    Dense {f : Wave ι | Domain (C.energy omega) f} ∧
    ∀ y z : Wave ι,
      (∀ x (hx : Domain (C.energy omega) x),
        inner ℂ (hamiltonian (C.energy omega) x hx) y = inner ℂ x z) ↔
      ∃ hy : Domain (C.energy omega) y, hamiltonian (C.energy omega) y hy = z := by
  refine ⟨hamiltonian_domain_dense _ (C.energy_continuous _), fun y z => ⟨?_, ?_⟩⟩
  · exact hamiltonian_maximal_adjoint _ (C.energy_continuous _) (C.energy_hermitian _) y z
  · rintro ⟨hy,rfl⟩ x hx
    exact hamiltonian_symmetric _ (C.energy_hermitian _) x y hx hy

#print axioms hamiltonian_domain_dense
#print axioms clock_hamiltonian_selfAdjoint_graph


theorem domain_zero (E : ℝ → Matrix ι ι ℂ) : Domain E 0 := by
  apply (memLp_congr_ae (g := (0 : ℝ → Guide ι)) ?_).2
    (MemLp.zero : MemLp (0 : ℝ → Guide ι) 2 volume)
  filter_upwards [Lp.coeFn_zero (E := Guide ι) (p := 2) (μ := (volume : Measure ℝ))] with P hP
  change (0 : Wave ι) P = 0 at hP
  simp [act]

theorem domain_add (E : ℝ → Matrix ι ι ℂ) (f g : Wave ι)
    (hf : Domain E f) (hg : Domain E g) : Domain E (f+g) := by
  apply (memLp_congr_ae ?_).2 ((show MemLp _ 2 volume from hf).add hg)
  filter_upwards [Lp.coeFn_add f g] with P hP
  change act (E P) ((f+g) P) = act (E P) (f P)+act (E P) (g P)
  rw [hP]
  exact (E P).toEuclideanLin.map_add _ _

theorem domain_smul (E : ℝ → Matrix ι ι ℂ) (f : Wave ι) (c : ℂ)
    (hf : Domain E f) : Domain E (c • f) := by
  apply (memLp_congr_ae ?_).2 ((show MemLp _ 2 volume from hf).const_smul c)
  filter_upwards [Lp.coeFn_smul c f] with P hP
  change act (E P) ((c • f) P) = c • act (E P) (f P)
  rw [hP]
  exact (E P).toEuclideanLin.map_smul _ _

/-- The actual domain, as a complex subspace of wave functions. -/
def energyDomain (E : ℝ → Matrix ι ι ℂ) : Submodule ℂ (Wave ι) where
  carrier := {f | Domain E f}
  zero_mem' := domain_zero E
  add_mem' := fun hf hg => domain_add E _ _ hf hg
  smul_mem' := fun c f hf => domain_smul E f c hf

/-- The densely defined Hamiltonian, with no artificial boundedness restriction. -/
def hamiltonianLinear (E : ℝ → Matrix ι ι ℂ) : energyDomain E →ₗ[ℂ] Wave ι where
  toFun f := hamiltonian E f f.property
  map_add' f g := by
    change hamiltonian E ((f:Wave ι)+(g:Wave ι)) (domain_add E _ _ f.property g.property) =
      hamiltonian E f f.property + hamiltonian E g g.property
    apply Lp.ext
    filter_upwards [hamiltonian_ae E ((f:Wave ι)+(g:Wave ι)) (domain_add E _ _ f.property g.property),
      hamiltonian_ae E f f.property, hamiltonian_ae E g g.property,
      Lp.coeFn_add (f:Wave ι) (g:Wave ι), Lp.coeFn_add (hamiltonian E f f.property)
      (hamiltonian E g g.property)] with P h1 h2 h3 h4 h5
    rw [h1,h5]
    change act (E P) (((f:Wave ι)+(g:Wave ι)) P) =
      hamiltonian E f f.property P + hamiltonian E g g.property P
    rw [h4,h2,h3]
    exact (E P).toEuclideanLin.map_add _ _
  map_smul' c f := by
    change hamiltonian E (c • (f:Wave ι)) (domain_smul E _ c f.property) =
      c • hamiltonian E f f.property
    apply Lp.ext
    filter_upwards [hamiltonian_ae E (c • (f:Wave ι)) (domain_smul E _ c f.property),
      hamiltonian_ae E f f.property,Lp.coeFn_smul c (f:Wave ι),
      Lp.coeFn_smul c (hamiltonian E f f.property)] with P h1 h2 h3 h4
    rw [h1,h4]
    change act (E P) ((c • (f:Wave ι)) P) = c • hamiltonian E f f.property P
    rw [h3,h2]
    exact (E P).toEuclideanLin.map_smul _ _

#print axioms hamiltonianLinear


/-- The imaginary shift on its complex linear energy domain. -/
def shiftedHamiltonian (E : ℝ → Matrix ι ι ℂ) (s : ℝ) : energyDomain E →ₗ[ℂ] Wave ι :=
  hamiltonianLinear E + ((s:ℂ)*I) • (energyDomain E).subtype

theorem shiftedHamiltonian_ae (E : ℝ → Matrix ι ι ℂ) (s : ℝ) (f : energyDomain E) :
    ⇑(shiftedHamiltonian E s f) =ᵐ[volume] fun P => act (shift (E P) s) ((f:Wave ι) P) := by
  change ⇑(hamiltonian E f f.property + ((s:ℂ)*I) • (f:Wave ι)) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (hamiltonian E f f.property) (((s:ℂ)*I) • (f:Wave ι)),
    Lp.coeFn_smul ((s:ℂ)*I) (f:Wave ι), hamiltonian_ae E f f.property] with P h1 h2 h3
  rw [h1]
  change hamiltonian E f f.property P + ((((s:ℂ)*I) • (f:Wave ι)) : Wave ι) P = _
  rw [h2,h3]
  exact (shift_act (E P) s ((f:Wave ι) P)).symm

theorem shiftedHamiltonian_bounds (E : ℝ → Matrix ι ι ℂ) (hH : ∀ P, (E P).IsHermitian)
    (s : ℝ) (hs : s^2=1) (f : energyDomain E) :
    ‖(f:Wave ι)‖ ≤ ‖shiftedHamiltonian E s f‖ ∧
      ‖hamiltonianLinear E f‖ ≤ ‖shiftedHamiltonian E s f‖ := by
  constructor
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [shiftedHamiltonian_ae E s f] with P hP
    rw [hP]
    exact (shift_norm_bound (E P) (hH P) s hs ((f:Wave ι) P)).1
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [shiftedHamiltonian_ae E s f,hamiltonian_ae E f f.property] with P hP hEP
    change ‖(hamiltonian E f f.property) P‖ ≤ _
    rw [hP,hEP]
    exact (shift_norm_bound (E P) (hH P) s hs ((f:Wave ι) P)).2

/-- The true inverse exists in both directions, not just as a right inverse. -/
theorem shiftedHamiltonian_bijective (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (s : ℝ) (hs : s^2=1) :
    Function.Bijective (shiftedHamiltonian E s) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have hb := (shiftedHamiltonian_bounds E hH s hs f).1
    rw [hf,norm_zero,norm_le_zero_iff] at hb
    exact Subtype.ext hb
  · intro g
    obtain ⟨f,hf,h⟩ := hamiltonian_resolvent_surjective E hE hH s hs g
    exact ⟨⟨f,hf⟩,h⟩

def matrixResolvent (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (s : ℝ) (hs : s^2=1) : Wave ι ≃ₗ[ℂ] energyDomain E :=
  (LinearEquiv.ofBijective (shiftedHamiltonian E s) (shiftedHamiltonian_bijective E hE hH s hs)).symm

theorem matrixResolvent_bounds (E : ℝ → Matrix ι ι ℂ) (hE : Continuous E)
    (hH : ∀ P, (E P).IsHermitian) (s : ℝ) (hs : s^2=1) (g : Wave ι) :
    ‖(matrixResolvent E hE hH s hs g : Wave ι)‖ ≤ ‖g‖ ∧
      ‖hamiltonianLinear E (matrixResolvent E hE hH s hs g)‖ ≤ ‖g‖ := by
  have hb := shiftedHamiltonian_bounds E hH s hs (matrixResolvent E hE hH s hs g)
  have hEq : shiftedHamiltonian E s (matrixResolvent E hE hH s hs g) = g :=
    (matrixResolvent E hE hH s hs).symm_apply_apply g
  simpa only [hEq] using hb

#print axioms shiftedHamiltonian_bijective
#print axioms matrixResolvent_bounds

end SAQG.Quantum.MatrixClockGenerator
