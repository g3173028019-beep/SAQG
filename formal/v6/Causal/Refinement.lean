import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Causal.FiniteStep
import SAQG.CutGluing

/-! §12.5: actual (not assumed) interval integral and convergence of cut refinements. -/
namespace SAQG.Causal
open MeasureTheory Set
noncomputable section

def heightRate (C a E Z p : ℝ) : ℝ :=
  C*(2*E+Z+3*a*p^2)/(p^2*(E+a*p^2)^2)

def refinedInterval (C a E Z x y : ℝ) : ℝ := ∫ p in x..y, heightRate C a E Z p

theorem rate_contOn {C a E Z : ℝ} (ha : 0<a) (hE : 0<E) :
    ContinuousOn (heightRate C a E Z) (Ioi 0) := by
  unfold heightRate
  have n : Continuous (fun p : ℝ => C*(2*E+Z+3*a*p^2)) := by fun_prop
  have d : Continuous (fun p : ℝ => p^2*(E+a*p^2)^2) := by fun_prop
  exact n.continuousOn.div d.continuousOn (fun p hp =>
    mul_ne_zero (pow_ne_zero _ (show 0<p from hp).ne')
      (pow_ne_zero _ (by positivity)))

theorem rate_integrable {C a E Z x y : ℝ} (ha : 0<a) (hE : 0<E) (hx : 0<x) (hy : 0<y) :
    IntervalIntegrable (heightRate C a E Z) volume x y := by
  apply ContinuousOn.intervalIntegrable
  apply (rate_contOn ha hE).mono
  intro q hq
  exact lt_of_lt_of_le (lt_min hx hy) hq.1

theorem refined_adds {C a E Z x b y : ℝ} (ha : 0<a) (hE : 0<E) (hx : 0<x) (hb : 0<b) (hy : 0<y) :
    refinedInterval C a E Z x b + refinedInterval C a E Z b y = refinedInterval C a E Z x y :=
  intervalIntegral.integral_add_adjacent_intervals (rate_integrable ha hE hx hb) (rate_integrable ha hE hb hy)

/-- At fixed first cut, the actual integral has the article's local rate.
The reciprocal is continuous locally because the endpoint is strictly positive. -/
theorem refined_tangent {C a E Z x y : ℝ} (ha : 0<a) (hE : 0<E) (hx : 0<x) (hy : 0<y) :
    HasDerivAt (refinedInterval C a E Z x) (heightRate C a E Z y) y := by
  apply intervalIntegral.integral_hasDerivAt_right (rate_integrable ha hE hx hy)
  · have hm : Measurable (heightRate C a E Z) := by unfold heightRate; fun_prop
    exact hm.stronglyMeasurable.stronglyMeasurableAtFilter
  · exact (rate_contOn ha hE y hy).continuousAt (Ioi_mem_nhds hy)

/-- A dependent chain of admissible time partitions. -/
inductive TimePartition : ℝ → ℝ → Type
  | same (p : ℝ) : TimePartition p p
  | step {p q y : ℝ} (ordered : p ≤ q) (tail : TimePartition q y) : TimePartition p y

def TimePartition.fine (δ : ℝ) : {x y : ℝ} → TimePartition x y → Prop
  | _, _, .same _ => True
  | x, _, @TimePartition.step _ q _ _ t => q-x < δ ∧ t.fine δ

def TimePartition.total (C a E Z : ℝ) : {x y : ℝ} → TimePartition x y → ℝ
  | _, _, .same _ => 0
  | x, _, @TimePartition.step _ q _ _ t =>
      SAQG.Sixth.CutGluing.rawInterval C a E Z x q + t.total C a E Z

theorem TimePartition.increases {x y : ℝ} (t : TimePartition x y) : x ≤ y := by
  induction t with
  | same => exact le_rfl
  | step h _ ih => exact le_trans h ih

theorem tag_mem {x y : ℝ} (hx : 0<x) (h : x≤y) : √(x*y) ∈ Icc x y := by
  have hy := lt_of_lt_of_le hx h
  have h' : 0 ≤ x*y := mul_nonneg hx.le hy.le
  constructor
  · nlinarith [Real.sq_sqrt h', mul_le_mul_of_nonneg_left h hx.le, Real.sqrt_nonneg (x*y)]
  · nlinarith [Real.sq_sqrt h', mul_le_mul_of_nonneg_right h hy.le, Real.sqrt_nonneg (x*y)]

theorem raw_is_tagged_term (C a E Z : ℝ) {x y : ℝ} (hx : 0<x) (h : x≤y) :
    SAQG.Sixth.CutGluing.rawInterval C a E Z x y = (y-x)*heightRate C a E Z (√(x*y)) := by
  have hy := lt_of_lt_of_le hx h
  unfold SAQG.Sixth.CutGluing.rawInterval heightRate
  rw [Real.sq_sqrt (mul_nonneg hx.le hy.le)]
  simp only [div_eq_mul_inv]
  ring

private theorem one_error {f : ℝ → ℝ} {x y q ε : ℝ} (hxy : x ≤ y)
    (hf : IntervalIntegrable f volume x y)
    (osc : ∀ p ∈ Icc x y, |f q - f p| ≤ ε) :
    |(y-x)*f q - (∫ p in x..y, f p)| ≤ ε*(y-x) := by
  have he : (y-x)*f q - (∫ p in x..y, f p) = ∫ p in x..y, (f q - f p) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hf, intervalIntegral.integral_const]
    rfl
  rw [he, ← Real.norm_eq_abs]
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a:=x) (b:=y) (C:=ε)
    (f := fun p => f q - f p) (by
      intro p hp
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le hxy] at hp
      exact osc p ⟨hp.1.le,hp.2⟩)
  simpa [abs_of_nonneg (sub_nonneg.mpr hxy)] using bound

private theorem refinement_bound {C a E Z X Y δ ε : ℝ} (ha : 0<a) (hE : 0<E)
    (hX : 0<X)
    (modulus : ∀ p ∈ Icc X Y, ∀ q ∈ Icc X Y, dist p q < δ →
        dist (heightRate C a E Z p) (heightRate C a E Z q) < ε)
    {x y : ℝ} (t : TimePartition x y) (hx : X≤x) (hy : y≤Y) (small : t.fine δ) :
    |t.total C a E Z - refinedInterval C a E Z x y| ≤ ε*(y-x) := by
  induction t with
  | same => simp [TimePartition.total, refinedInterval]
  | @step x q y hxq t ih =>
    have hs₁ : q-x < δ := small.1
    have hs₂ : t.fine δ := small.2
    have hqY := le_trans t.increases hy
    have hXq := le_trans hx hxq
    have x0 := lt_of_lt_of_le hX hx
    have q0 := lt_of_lt_of_le hX hXq
    have y0 := lt_of_lt_of_le q0 t.increases
    obtain ⟨tag_lo,tag_hi⟩ := tag_mem x0 hxq
    let F := heightRate C a E Z
    have first : |SAQG.Sixth.CutGluing.rawInterval C a E Z x q - refinedInterval C a E Z x q|
        ≤ ε*(q-x) := by
      rw [raw_is_tagged_term C a E Z x0 hxq]
      apply one_error hxq (rate_integrable ha hE x0 q0)
      intro p hp
      have d : dist (√(x*q)) p < δ := by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩) hs₁
      have b := modulus _ ⟨hx.trans tag_lo,tag_hi.trans hqY⟩ _
        ⟨hx.trans hp.1,hp.2.trans hqY⟩ d
      exact (by simpa only [Real.dist_eq] using b.le)
    have second := ih hXq hy hs₂
    simp only [TimePartition.total]
    rw [← refined_adds ha hE x0 q0 y0]
    have reorder : ∀ u v r s : ℝ, u+v-(r+s) = (u-r)+(v-s) := by intros; ring
    rw [reorder]
    exact (abs_add_le _ _).trans (by linarith)

theorem refinement_converges {C a E Z x y : ℝ} (ha : 0<a) (hE : 0<E)
    (hx : 0<x) (hxy : x≤y) {ε : ℝ} (hε : 0<ε) :
    ∃ δ > 0, ∀ P : TimePartition x y, P.fine δ →
      |P.total C a E Z - refinedInterval C a E Z x y| < ε := by
  let η := ε/(y-x+1)
  have ηpos : 0<η := div_pos hε (by linarith)
  have hc : ContinuousOn (heightRate C a E Z) (Icc x y) :=
    (rate_contOn ha hE).mono fun _ p => hx.trans_le p.1
  obtain ⟨δ,hδ,hm⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) η ηpos
  refine ⟨δ,hδ,fun P hP => ?_⟩
  have b := refinement_bound ha hE hx hm P le_rfl le_rfl hP
  apply lt_of_le_of_lt b
  change ε/(y-x+1)*(y-x) < ε
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ (show 0<y-x+1 by linarith)).2 (by nlinarith)

/-- Bound in refinement_converges tests a nonempty class for every δ>0:
an explicit equally spaced partition can always be built. -/
theorem TimePartition.exists_fine {x y δ : ℝ} (hxy : x≤y) (hδ : 0<δ) :
    ∃ P : TimePartition x y, P.fine δ := by
  have stream (step : ℝ) (hstep : 0≤step) (sδ : step<δ) (n : ℕ) (a : ℝ) :
      ∃ P : TimePartition a (a+(n:ℝ)*step), P.fine δ := by
    induction n generalizing a with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact ⟨.same a,trivial⟩
    | succ n ih =>
      obtain ⟨P,hP⟩ := ih (a+step)
      have e : a+step+(n:ℝ)*step = a+((n+1:ℕ):ℝ)*step := by push_cast; ring
      refine ⟨e ▸ .step (le_add_of_nonneg_right hstep) P, ?_⟩
      generalize a+step+(n:ℝ)*step = z at e P ⊢
      cases e
      exact ⟨by linarith, hP⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/δ)
  have hn0 : 0 < (n:ℝ) := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hxy) hδ.le) hn
  let w := (y-x)/(n:ℝ)
  have hw : 0≤w := div_nonneg (sub_nonneg.mpr hxy) hn0.le
  have hwd : w<δ := (div_lt_iff₀ hn0).2 (by
    have g := (div_lt_iff₀ hδ).1 hn
    nlinarith)
  have en : x+(n:ℝ)*w = y := by
    dsimp only [w]
    field_simp [hn0.ne']
    ring
  rw [← en]
  exact stream w hw hwd n x

/-- A candidate additive law whose actual right tangent on diagonal equals
heightRate is forced to agree with the displayed integral. Additivity is used
to transport the diagonal derivative to every interval. -/
theorem refined_unique {C a E Z x y : ℝ} (ha : 0<a) (hE : 0<E) (hx : 0<x) (hxy : x≤y)
    (J : ℝ → ℝ → ℝ)
    (cont : ContinuousOn (J x) (Icc x y))
    (adds : ∀ q∈Icc x y, ∀ r≥q, J x q+J q r=J x r)
    (tan : ∀ q∈Icc x y, HasDerivWithinAt (J q) (heightRate C a E Z q) (Ici q) q) :
    J x y = refinedInterval C a E Z x y := by
  have hderJ : ∀ z∈Ico x y, HasDerivWithinAt (J x) (heightRate C a E Z z) (Ici z) z := by
    intro q hq
    have hqc : q∈Icc x y := ⟨hq.1,hq.2.le⟩
    have h := (tan q hqc).const_add (J x q)
    exact h.congr (fun z hz => (adds q hqc z hz).symm) ((adds q hqc q le_rfl).symm)
  have hderT : ∀ z∈Icc x y, HasDerivAt (refinedInterval C a E Z x) (heightRate C a E Z z) z :=
    fun z hz => refined_tangent ha hE hx (hx.trans_le hz.1)
  have hcontT : ContinuousOn (refinedInterval C a E Z x) (Icc x y) :=
    fun z hz => (hderT z hz).continuousAt.continuousWithinAt
  have hself : J x x=0 := by
    have v := adds x ⟨le_rfl,hxy⟩ x le_rfl
    linarith
  exact eq_of_has_deriv_right_eq hderJ
    (fun q hq => (hderT q ⟨hq.1,hq.2.le⟩).hasDerivWithinAt) cont hcontT
    (by simpa [refinedInterval] using hself) y ⟨hxy,le_rfl⟩

#print axioms refined_adds
#print axioms refined_tangent
#print axioms raw_is_tagged_term
#print axioms refinement_converges
#print axioms TimePartition.exists_fine
#print axioms refined_unique
end
end SAQG.Causal
