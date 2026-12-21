import Quantum.RotatingBubble
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The signed unequal-mass rotating guide on the actual two-dimensional
momentum plane (org:inertia). Use a *centered* common hard cutoff and a
symmetric p,−p pair; no translation of a finite cutoff. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 800000
namespace SAQG.Quantum.RotatingCutoff
open SAQG.Full.Dynamics SAQG.Quantum.RotatingBubble

abbrev Momentum := ℝ × ℝ

def staticDen (m : ℝ) (k : Momentum) : ℝ := magSq k+m^2

def shiftedDen (m p : ℝ) (k : Momentum) : ℝ := staticDen m (k.1+p,k.2)

def meanPair (d e p : ℝ) (k : Momentum) : ℝ :=
  (barePair |e| |d| p k+barePair |e| |d| (-p) k)/2

/-- Exact p²-divided difference, defined continuously also at p=0. -/
def pairQuotient (d e p : ℝ) (k : Momentum) : ℝ :=
  ((4*k.1^2-(staticDen d k+p^2))/staticDen d k) *
    ((staticDen e k)⁻¹*(shiftedDen d p k)⁻¹*(shiftedDen d (-p) k)⁻¹)

theorem static_pos (m : ℝ) (hm : m ≠ 0) (k : Momentum) : 0 < staticDen m k := by
  unfold staticDen magSq
  have h := sq_pos_of_ne_zero hm
  positivity

theorem shifted_pos (m p : ℝ) (hm : m ≠ 0) (k : Momentum) : 0 < shiftedDen m p k :=
  static_pos m hm _

private theorem pair_eq_inverses (d e p : ℝ) (k : Momentum) :
    barePair |e| |d| p k = (staticDen e k)⁻¹*(shiftedDen d p k)⁻¹ := by
  simp [barePair,staticDen,shiftedDen]

theorem mean_difference (d e p : ℝ) (hd : d ≠ 0) (he : e ≠ 0) (k : Momentum) :
    meanPair d e p k-meanPair d e 0 k = p^2*pairQuotient d e p k := by
  have hz : shiftedDen d 0 k = staticDen d k := by
    rcases k with ⟨k₁,k₂⟩
    simp [shiftedDen]
  let a := staticDen d k
  let b := staticDen e k
  have hp : shiftedDen d p k = a+2*k.1*p+p^2 := by
    unfold shiftedDen a staticDen magSq
    dsimp
    ring
  have hm : shiftedDen d (-p) k = a-2*k.1*p+p^2 := by
    unfold shiftedDen a staticDen magSq
    dsimp
    ring
  have ha : a ≠ 0 := (static_pos d hd k).ne'
  have hb : b ≠ 0 := (static_pos e he k).ne'
  have hp0 : a+2*k.1*p+p^2 ≠ 0 := hp ▸ (shifted_pos d p hd k).ne'
  have hm0 : a-2*k.1*p+p^2 ≠ 0 := hm ▸ (shifted_pos d (-p) hd k).ne'
  simp only [meanPair,pair_eq_inverses,neg_zero,hz,pairQuotient,hp,hm]
  change (b⁻¹*(a+2*k.1*p+p^2)⁻¹+b⁻¹*(a-2*k.1*p+p^2)⁻¹)/2-
      (b⁻¹*a⁻¹+b⁻¹*a⁻¹)/2 =
    p^2*(((4*k.1^2-(a+p^2))/a)*(b⁻¹*(a+2*k.1*p+p^2)⁻¹*(a-2*k.1*p+p^2)⁻¹))
  field_simp [ha,hb,hp0,hm0]
  ring

theorem meanPair_continuous (d e : ℝ) (hd : d ≠ 0) (_he : e ≠ 0) (k : Momentum) :
    Continuous (fun p => meanPair d e p k) := by
  have hs : Continuous fun p => shiftedDen d p k := by unfold shiftedDen staticDen magSq; fun_prop
  have hPlus := hs.inv₀ (fun p => (shifted_pos d p hd k).ne')
  have hMinus : Continuous (fun p : ℝ => (shiftedDen d (-p) k)⁻¹) := hPlus.comp continuous_neg
  have hc : Continuous (fun _ : ℝ => (staticDen e k)⁻¹) := continuous_const
  simp_rw [meanPair,pair_eq_inverses]
  exact ((hc.mul hPlus).add (hc.mul hMinus)).div_const 2


theorem pairQuotient_continuous (d e : ℝ) (hd : d ≠ 0) (_he : e ≠ 0) (k : Momentum) :
    Continuous fun p => pairQuotient d e p k := by
  have hs : Continuous fun p => shiftedDen d p k := by unfold shiftedDen staticDen magSq; fun_prop
  have hPlus := hs.inv₀ (fun p => (shifted_pos d p hd k).ne')
  have hMinus := hPlus.comp continuous_neg
  unfold pairQuotient
  exact (((continuous_const.sub (continuous_const.add (continuous_id.pow 2))).div_const _).mul
    ((continuous_const.mul hPlus).mul hMinus))

theorem meanPair_measurable (d e p : ℝ) : Measurable (meanPair d e p) := by
  unfold meanPair barePair magSq
  fun_prop

theorem pairQuotient_measurable (d e p : ℝ) : Measurable (pairQuotient d e p) := by
  unfold pairQuotient shiftedDen staticDen magSq
  fun_prop

def cutoffConstant (δ : ℝ) : ℝ := 2+2/δ

def cutoffWindow (δ : ℝ) (k : Momentum) : ℝ := (magSq k+δ)⁻¹^2

private theorem inv_bounded (m δ : ℝ) (hδ : 0 < δ) (hm : δ ≤ m^2) (k : Momentum) :
    (staticDen m k)⁻¹ ≤ (magSq k+δ)⁻¹ :=
  inv_anti₀ (by unfold magSq; positivity) (add_le_add_right hm _)

private theorem shifted_inv_bounded (m δ p : ℝ) (hδ : 0 < δ) (hm : δ ≤ m^2)
    (hp : |p| ≤ 1) (k : Momentum) :
    (shiftedDen m p k)⁻¹ ≤ cutoffConstant δ*(magSq k+δ)⁻¹ := by
  have hp2 : p^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg p) hp 2
    simpa [sq_abs] using h
  have h₁ := inv_bounded m δ hδ hm (k.1+p,k.2)
  have h₂ := translated_inv_bound k p δ hδ
  refine h₁.trans (h₂.trans ?_)
  unfold cutoffConstant
  apply mul_le_mul_of_nonneg_right _ (by unfold magSq; positivity)
  apply add_le_add_right
  exact div_le_div_of_nonneg_right (by linarith) hδ.le

theorem meanPair_bound (d e δ p : ℝ) (hδ : 0 < δ) (hd : δ ≤ d^2) (he : δ ≤ e^2)
    (hp : |p| ≤ 1) (k : Momentum) :
    ‖meanPair d e p k‖ ≤ cutoffConstant δ*cutoffWindow δ k := by
  have hd0 : d ≠ 0 := by intro h; simp [h] at hd; linarith
  have he0 : e ≠ 0 := by intro h; simp [h] at he; linarith
  let w := (magSq k+δ)⁻¹
  let C := cutoffConstant δ
  have hA : (staticDen e k)⁻¹ ≤ w := inv_bounded e δ hδ he k
  have hB := shifted_inv_bounded d δ p hδ hd hp k
  have hC := shifted_inv_bounded d δ (-p) hδ hd (by simpa using hp) k
  have hpos : 0 ≤ (staticDen e k)⁻¹ := inv_nonneg.2 (static_pos e he0 k).le
  have hw : 0 ≤ w := by unfold w magSq; positivity
  have hp0 : 0 ≤ (shiftedDen d p k)⁻¹ := inv_nonneg.2 (shifted_pos d p hd0 k).le
  have hm0 : 0 ≤ (shiftedDen d (-p) k)⁻¹ := inv_nonneg.2 (shifted_pos d (-p) hd0 k).le
  have hr1 := mul_le_mul hA hB hp0 hw
  have hr2 := mul_le_mul hA hC hm0 hw
  rw [meanPair,pair_eq_inverses,pair_eq_inverses,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  change ((staticDen e k)⁻¹*(shiftedDen d p k)⁻¹+
    (staticDen e k)⁻¹*(shiftedDen d (-p) k)⁻¹)/2 ≤ C*w^2
  have hE : w*(C*w) = C*w^2 := by ring
  linarith

def quotientConstant (δ : ℝ) : ℝ := ((5+δ⁻¹)*δ⁻¹)*(cutoffConstant δ)^2

theorem pairQuotient_bound (d e δ p : ℝ) (hδ : 0 < δ) (hd : δ ≤ d^2) (he : δ ≤ e^2)
    (hp : |p| ≤ 1) (k : Momentum) :
    ‖pairQuotient d e p k‖ ≤ quotientConstant δ*cutoffWindow δ k := by
  have hd0 : d ≠ 0 := by intro h; simp [h] at hd; linarith
  have he0 : e ≠ 0 := by intro h; simp [h] at he; linarith
  let a := staticDen d k
  let w := (magSq k+δ)⁻¹
  let C := cutoffConstant δ
  have ha : 0 < a := static_pos d hd0 k
  have hw : 0 ≤ w := by unfold w magSq; positivity
  have hC : 0 ≤ C := by unfold C cutoffConstant; positivity
  have hp2 : p^2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg p) hp 2
  have haδ : δ ≤ a := by unfold a staticDen magSq; nlinarith [sq_nonneg k.1,sq_nonneg k.2]
  have hka : k.1^2 ≤ a := by unfold a staticDen magSq; nlinarith [sq_nonneg k.2,sq_nonneg d]
  have hi : 1 ≤ δ⁻¹*a := by
    rw [mul_comm,← div_eq_mul_inv,le_div_iff₀ hδ]
    simpa using haδ
  have hN : |(4*k.1^2-(a+p^2))/a| ≤ 5+δ⁻¹ := by
    rw [abs_div,abs_of_pos ha,div_le_iff₀ ha]
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg k.1]
  have heb : (staticDen e k)⁻¹ ≤ δ⁻¹ := by
    apply inv_anti₀ hδ
    unfold staticDen magSq
    nlinarith [sq_nonneg k.1,sq_nonneg k.2]
  have hp0 : 0 ≤ (shiftedDen d p k)⁻¹ := inv_nonneg.2 (shifted_pos d p hd0 k).le
  have hm0 : 0 ≤ (shiftedDen d (-p) k)⁻¹ := inv_nonneg.2 (shifted_pos d (-p) hd0 k).le
  have he0p : 0 ≤ (staticDen e k)⁻¹ := inv_nonneg.2 (static_pos e he0 k).le
  have hPlus := shifted_inv_bounded d δ p hδ hd hp k
  have hMinus := shifted_inv_bounded d δ (-p) hδ hd (by simpa using hp) k
  have hB := mul_le_mul heb hPlus hp0 (inv_nonneg.2 hδ.le)
  have hD := mul_le_mul hB hMinus hm0 (by positivity : 0 ≤ δ⁻¹*(C*w))
  have hE := mul_le_mul hN hD (by positivity :
      0 ≤ (staticDen e k)⁻¹*(shiftedDen d p k)⁻¹*(shiftedDen d (-p) k)⁻¹)
      (by positivity : 0 ≤ 5+δ⁻¹)
  rw [pairQuotient,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity :
      0 ≤ (staticDen e k)⁻¹*(shiftedDen d p k)⁻¹*(shiftedDen d (-p) k)⁻¹)]
  exact hE.trans_eq (by dsimp [quotientConstant,cutoffWindow,C,w]; ring)

/-- A centered ball in squared radius. A transfer never changes this set. -/
def cutoff (R : ℝ) : Set Momentum := {k | magSq k ≤ R}

theorem cutoff_measurable (R : ℝ) : MeasurableSet (cutoff R) := by
  unfold cutoff magSq
  exact measurableSet_le (by fun_prop) measurable_const

theorem cutoffWindow_integrable (δ : ℝ) (hδ : 0 < δ) : Integrable (cutoffWindow δ) := by
  exact window_integrable δ hδ

theorem pairQuotient_integrable (d e δ p : ℝ) (hδ : 0 < δ) (hd : δ ≤ d^2)
    (he : δ ≤ e^2) (hp : |p| ≤ 1) : Integrable (pairQuotient d e p) := by
  apply ((cutoffWindow_integrable δ hδ).const_mul (quotientConstant δ)).mono'
    (pairQuotient_measurable d e p).aestronglyMeasurable
  exact Eventually.of_forall (pairQuotient_bound d e δ p hδ hd he hp)

theorem meanPair_integrable (d e : ℝ) (hd : d ≠ 0) (he : e ≠ 0) (p : ℝ) :
    Integrable (meanPair d e p) := by
  unfold meanPair
  exact ((plane_pair_integrable |e| |d| p (abs_pos.mpr he) (abs_pos.mpr hd)).add
    (plane_pair_integrable |e| |d| (-p) (abs_pos.mpr he) (abs_pos.mpr hd))).div_const 2

private theorem cutoffDCT {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    (F : ℝ → Momentum → ℝ) (p R : α → ℝ) (hp : Tendsto p l (𝓝 0))
    (hR : Tendsto R l atTop) (hc : ∀ k, Continuous (fun r => F r k))
    (hm : ∀ r, Measurable (F r)) (bound : Momentum → ℝ) (hi : Integrable bound)
    (hb : ∀ r, |r| ≤ 1 → ∀ k, ‖F r k‖ ≤ bound k) :
    Tendsto (fun i => ∫ k in cutoff (R i), F (p i) k) l (𝓝 (∫ k, F 0 k)) := by
  simp_rw [← integral_indicator (cutoff_measurable _)]
  apply tendsto_integral_filter_of_dominated_convergence bound
  · exact Eventually.of_forall (fun i => ((hm (p i)).indicator (cutoff_measurable _)).aestronglyMeasurable)
  · have hp1 : ∀ᶠ i in l, |p i| ≤ 1 := by
      have hball := hp (Metric.ball_mem_nhds (0:ℝ) (by norm_num : 0 < (1:ℝ)))
      filter_upwards [hball] with i hi
      change dist (p i) 0 < 1 at hi
      simpa [Real.dist_eq] using hi.le
    filter_upwards [hp1] with i hi
    apply Eventually.of_forall
    intro k
    by_cases hk : k ∈ cutoff (R i)
    · simpa [indicator_of_mem hk] using hb (p i) hi k
    · rw [indicator_of_notMem hk,norm_zero]
      exact (norm_nonneg _).trans (hb 0 (by simp) k)
  · exact hi
  · apply Eventually.of_forall
    intro k
    have hk : ∀ᶠ i in l, k ∈ cutoff (R i) := hR.eventually (eventually_ge_atTop (magSq k))
    have ht := (hc k).continuousAt.tendsto.comp hp
    apply ht.congr'
    filter_upwards [hk] with i hik
    exact (indicator_of_mem hik _).symm

theorem cutoff_pairQuotient_tendsto {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    (d e : ℝ) (hd : d ≠ 0) (he : e ≠ 0) (p R : α → ℝ)
    (hp : Tendsto p l (𝓝 0)) (hR : Tendsto R l atTop) :
    Tendsto (fun i => ∫ k in cutoff (R i), pairQuotient d e (p i) k) l
      (𝓝 (∫ k, pairQuotient d e 0 k)) := by
  let δ := min (d^2) (e^2)
  have hδ : 0 < δ := lt_min (sq_pos_of_ne_zero hd) (sq_pos_of_ne_zero he)
  exact cutoffDCT (pairQuotient d e) p R hp hR (pairQuotient_continuous d e hd he)
    (pairQuotient_measurable d e) _ ((cutoffWindow_integrable δ hδ).const_mul (quotientConstant δ))
    (fun r hr k => pairQuotient_bound d e δ r hδ (min_le_left _ _) (min_le_right _ _) hr k)

theorem cutoff_meanPair_tendsto {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    (d e : ℝ) (hd : d ≠ 0) (he : e ≠ 0) (p R : α → ℝ)
    (hp : Tendsto p l (𝓝 0)) (hR : Tendsto R l atTop) :
    Tendsto (fun i => ∫ k in cutoff (R i), meanPair d e (p i) k) l
      (𝓝 (∫ k, meanPair d e 0 k)) := by
  let δ := min (d^2) (e^2)
  have hδ : 0 < δ := lt_min (sq_pos_of_ne_zero hd) (sq_pos_of_ne_zero he)
  exact cutoffDCT (meanPair d e) p R hp hR (meanPair_continuous d e hd he)
    (meanPair_measurable d e) _ ((cutoffWindow_integrable δ hδ).const_mul (cutoffConstant δ))
    (fun r hr k => meanPair_bound d e δ r hδ (min_le_left _ _) (min_le_right _ _) hr k)

#print axioms mean_difference
#print axioms pairQuotient_bound
#print axioms cutoff_pairQuotient_tendsto
#print axioms cutoff_meanPair_tendsto

private theorem barePair_reflect (d e p : ℝ) (k : Momentum) :
    barePair |e| |d| (-p) k = barePair |e| |d| p (-k) := by
  have h₁ : magSq (-k) = magSq k := by unfold magSq; simp
  have h₂ : magSq ((-k).1+p,(-k).2) = magSq (k.1 + -p,k.2) := by
    unfold magSq
    simp only [Prod.fst_neg,Prod.snd_neg,neg_sq]
    ring
  simp only [barePair,h₁,h₂]

/-- The only finite-cutoff relabeling is reflection of the same centered
set. No p-translation is asserted for restricted integrals. -/
theorem cutoff_barePair_even (d e p R : ℝ) :
    (∫ k in cutoff R, barePair |e| |d| (-p) k) =
      ∫ k in cutoff R, barePair |e| |d| p k := by
  simp_rw [← integral_indicator (cutoff_measurable R)]
  let F := (cutoff R).indicator (barePair |e| |d| p)
  have hEq : (cutoff R).indicator (barePair |e| |d| (-p)) = fun k => F (-k) := by
    funext k
    have he : -k ∈ cutoff R ↔ k ∈ cutoff R := by unfold cutoff magSq; simp
    by_cases hk : k ∈ cutoff R
    · rw [indicator_of_mem hk]
      exact (barePair_reflect d e p k).trans (indicator_of_mem (he.2 hk) _).symm
    · rw [indicator_of_notMem hk]
      exact (indicator_of_notMem (fun h => hk (he.1 h)) _).symm
  rw [hEq]
  exact integral_neg_eq_self F volume

theorem cutoff_meanPair_eq (d e p R : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    (∫ k in cutoff R, meanPair d e p k) = ∫ k in cutoff R, barePair |e| |d| p k := by
  unfold meanPair
  rw [integral_div,integral_add
    (plane_pair_integrable |e| |d| p (abs_pos.mpr he) (abs_pos.mpr hd)).integrableOn
    (plane_pair_integrable |e| |d| (-p) (abs_pos.mpr he) (abs_pos.mpr hd)).integrableOn,
    cutoff_barePair_even]
  ring

theorem cutoff_subtraction (d e p R : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    (∫ k in cutoff R, meanPair d e p k)-(∫ k in cutoff R, meanPair d e 0 k) =
      p^2*(∫ k in cutoff R, pairQuotient d e p k) := by
  rw [← integral_sub (meanPair_integrable d e hd he p).integrableOn
    (meanPair_integrable d e hd he 0).integrableOn]
  simp_rw [mean_difference d e p hd he]
  exact integral_const_mul _ _

/-- The local insertion is canceled before integration; no full-plane
integrability of the individual local tadpole has been used. -/
theorem canceled_local_term (contact : Momentum → ℝ) (d e p R : ℝ)
    (hd : d ≠ 0) (he : e ≠ 0) :
    (∫ k in cutoff R, (contact k+meanPair d e p k)-(contact k+meanPair d e 0 k)) =
      p^2*(∫ k in cutoff R, pairQuotient d e p k) := by
  simp only [add_sub_add_left_eq_sub]
  simp_rw [mean_difference d e p hd he]
  exact integral_const_mul _ _

theorem full_meanPair_norm (d e p : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    (∫ k, meanPair d e p k)/(2*Real.pi)^2 = bubbleCore d e (p^2)/(4*Real.pi) := by
  have hA := plane_pair_bubble d e p hd he
  have hB := plane_pair_bubble d e (-p) hd he
  rw [neg_sq] at hB
  unfold meanPair
  rw [integral_div,integral_add
    (plane_pair_integrable |e| |d| p (abs_pos.mpr he) (abs_pos.mpr hd))
    (plane_pair_integrable |e| |d| (-p) (abs_pos.mpr he) (abs_pos.mpr hd))]
  rw [div_right_comm _ 2 ((2*Real.pi)^2),add_div,hA,hB]
  ring

private theorem full_quotient_norm (d e p : ℝ) (hd : d ≠ 0) (he : e ≠ 0)
    (hp : p ≠ 0) :
    (∫ k, pairQuotient d e p k)/(2*Real.pi)^2 =
      ((bubbleCore d e (p^2)-bubbleCore d e 0)/p^2)/(4*Real.pi) := by
  have hI : (∫ k, meanPair d e p k)-(∫ k, meanPair d e 0 k) =
      p^2*(∫ k, pairQuotient d e p k) := by
    rw [← integral_sub (meanPair_integrable d e hd he p) (meanPair_integrable d e hd he 0)]
    simp_rw [mean_difference d e p hd he]
    exact integral_const_mul _ _
  have hN := congrArg (fun z : ℝ => z/(2*Real.pi)^2) hI
  simp only [sub_div,mul_div_assoc,full_meanPair_norm d e _ hd he,zero_pow (by decide : 2 ≠ 0)] at hN
  calc
    _ = ((bubbleCore d e (p^2)/(4*Real.pi))-(bubbleCore d e 0/(4*Real.pi)))/p^2 := by
      apply (eq_div_iff (pow_ne_zero 2 hp)).2
      rw [mul_comm]
      exact hN.symm
    _ = _ := by ring

private theorem full_quotient_tendsto (d e : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    Tendsto (fun p : ℝ => ∫ k, pairQuotient d e p k) (𝓝[≠] 0)
      (𝓝 (∫ k, pairQuotient d e 0 k)) := by
  let δ := min (d^2) (e^2)
  have hδ : 0 < δ := lt_min (sq_pos_of_ne_zero hd) (sq_pos_of_ne_zero he)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun k => quotientConstant δ*cutoffWindow δ k) ?_ ?_
    ((cutoffWindow_integrable δ hδ).const_mul (quotientConstant δ)) ?_
  · exact Eventually.of_forall (fun p => (pairQuotient_measurable d e p).aestronglyMeasurable)
  · have hsmall : ∀ᶠ p in 𝓝[≠] (0:ℝ), |p| ≤ 1 := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1)] with p hp
      change dist p 0 < 1 at hp
      simpa [Real.dist_eq] using hp.le
    filter_upwards [hsmall] with p hp
    exact Eventually.of_forall (pairQuotient_bound d e δ p hδ (min_le_left _ _) (min_le_right _ _) hp)
  · apply Eventually.of_forall
    intro k
    have ht : Tendsto (fun p : ℝ => pairQuotient d e p k) (𝓝 0)
        (𝓝 (pairQuotient d e 0 k)) := (pairQuotient_continuous d e hd he k).continuousAt.tendsto
    exact ht.mono_left nhdsWithin_le_nhds

private theorem square_punctured :
    Tendsto (fun p : ℝ => p^2) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun p : ℝ => p^2) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ => p^2) := continuous_id.pow 2
      simpa only [zero_pow (by decide : 2 ≠ 0)] using (hc.continuousAt (x:=0)).tendsto
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact pow_ne_zero 2 hp

/-- The analytic momentum integral of the limiting quotient has the
same normalization as the previously derived parameter slope. -/
theorem limitingQuotient_norm (d e : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    (∫ k, pairQuotient d e 0 k)/(2*Real.pi)^2 = bubbleCoreSlope d e/(4*Real.pi) := by
  have hA := (full_quotient_tendsto d e hd he).div_const ((2*Real.pi)^2)
  have hB' := ((bubbleCore_hasDeriv d e hd he).1.tendsto_slope_zero.comp square_punctured).div_const
    (4*Real.pi)
  have hB : Tendsto
      (fun p : ℝ => ((bubbleCore d e (p^2)-bubbleCore d e 0)/p^2)/(4*Real.pi))
      (𝓝[≠] 0) (𝓝 (bubbleCoreSlope d e/(4*Real.pi))) := by
    simpa [Function.comp_def,zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using hB'
  have hE :
      (fun p : ℝ => ((bubbleCore d e (p^2)-bubbleCore d e 0)/p^2)/(4*Real.pi)) =ᶠ[𝓝[≠] 0]
      (fun p : ℝ => (∫ k, pairQuotient d e p k)/(2*Real.pi)^2) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (full_quotient_norm d e p hd he hp).symm
  exact tendsto_nhds_unique hA (hB.congr' hE)

theorem scalar_kinetic_joint_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    (hbar d e A : ℝ) (hd : d ≠ 0) (he : e ≠ 0) (p R : α → ℝ)
    (hp : Tendsto p l (𝓝 0)) (hR : Tendsto R l atTop) :
    Tendsto (fun i => -hbar/2*(((d+e)*A)^2*((∫ k in cutoff (R i),
      pairQuotient d e (p i) k)/(2*Real.pi)^2))) l
      (𝓝 (hbar/(8*Real.pi)*(∫ u in (0:ℝ)..1, SAQG.Quantum.scalarInertiaKernel d e A u))) := by
  have hA := ((cutoff_pairQuotient_tendsto d e hd he p R hp hR).div_const
    ((2*Real.pi)^2)).const_mul (((d+e)*A)^2) |>.const_mul (-hbar/2)
  rw [limitingQuotient_norm d e hd he] at hA
  have hD := ((bubbleCore_hasDeriv d e hd he).1.const_mul (((d+e)*A)^2)).const_mul
    (-hbar/(8*Real.pi))
  have hEq := hD.unique (scalarPair_positiveKernel hbar d e A hd he)
  rw [← hEq]
  convert hA using 1
  field_simp [Real.pi_ne_zero]
  ring

theorem majorana_kinetic_joint_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    (hbar d e A : ℝ) (hd : d ≠ 0) (he : e ≠ 0) (p R : α → ℝ)
    (hp : Tendsto p l (𝓝 0)) (hR : Tendsto R l atTop) :
    Tendsto (fun i => hbar/2*(A^2*((d+e)^2*((∫ k in cutoff (R i),
      pairQuotient d e (p i) k)/(2*Real.pi)^2)+((∫ k in cutoff (R i),
      meanPair d e (p i) k)/(2*Real.pi)^2)))) l
      (𝓝 (hbar/(8*Real.pi)*(∫ u in (0:ℝ)..1, SAQG.Quantum.majoranaInertiaKernel d e A u))) := by
  have hQ := ((cutoff_pairQuotient_tendsto d e hd he p R hp hR).div_const
    ((2*Real.pi)^2)).const_mul ((d+e)^2)
  have hM := (cutoff_meanPair_tendsto d e hd he p R hp hR).div_const ((2*Real.pi)^2)
  have hA := ((hQ.add hM).const_mul (A^2)).const_mul (hbar/2)
  rw [limitingQuotient_norm d e hd he, full_meanPair_norm d e 0 hd he, zero_pow (by decide : 2 ≠ 0)] at hA
  have hD : HasDerivAt (majoranaPairResponse hbar d e A)
      (hbar/(8*Real.pi)*(A^2*bubbleCore d e 0+A^2*(d+e)^2*bubbleCoreSlope d e)) 0 := by
    have h := ((((hasDerivAt_id (0:ℝ)).const_add ((d+e)^2)).const_mul (A^2)).mul
      (bubbleCore_hasDeriv d e hd he).1).const_mul (hbar/(8*Real.pi))
    change HasDerivAt (fun r : ℝ => hbar/(8*Real.pi)*(A^2*((d+e)^2+r)*bubbleCore d e r)) _ 0
    simpa only [id,mul_one,add_zero,Pi.mul_apply] using h
  have hEq := hD.unique (majoranaPair_positiveKernel hbar d e A hd he)
  rw [← hEq]
  convert hA using 1
  field_simp [Real.pi_ne_zero]
  ring

#print axioms cutoff_barePair_even
#print axioms canceled_local_term
#print axioms limitingQuotient_norm
#print axioms scalar_kinetic_joint_limit
#print axioms majorana_kinetic_joint_limit


/-- The fixed-regulator scalar Hessian numerator really is the
subtracted physical loop. For p≠0 this is the division by p² used above. -/
theorem scalar_cutoff_hessian_exact (hbar d e A p R : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    -hbar/2*(((d+e)*A)^2 *((∫ k in cutoff R, barePair |e| |d| p k)-
      (∫ k in cutoff R, barePair |e| |d| 0 k))/(2*Real.pi)^2) =
      p^2*(-hbar/2*(((d+e)*A)^2*((∫ k in cutoff R, pairQuotient d e p k)/(2*Real.pi)^2))) := by
  rw [← cutoff_meanPair_eq d e p R hd he,← cutoff_meanPair_eq d e 0 R hd he,
    cutoff_subtraction d e p R hd he]
  ring

/-- Analogous exact spin-traced Majorana identity, with the extra
p²-weighted mean bubble and the source's opposite sign. -/
theorem majorana_cutoff_hessian_exact (hbar d e A p R : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    hbar/2*(A^2*(((d+e)^2+p^2)*(∫ k in cutoff R, barePair |e| |d| p k)-
      (d+e)^2*(∫ k in cutoff R, barePair |e| |d| 0 k))/(2*Real.pi)^2) =
      p^2*(hbar/2*(A^2*((d+e)^2*((∫ k in cutoff R, pairQuotient d e p k)/(2*Real.pi)^2)+
        ((∫ k in cutoff R, meanPair d e p k)/(2*Real.pi)^2)))) := by
  rw [← cutoff_meanPair_eq d e p R hd he,← cutoff_meanPair_eq d e 0 R hd he]
  have h := cutoff_subtraction d e p R hd he
  linear_combination (hbar/2*A^2*(d+e)^2/(2*Real.pi)^2)*h

#print axioms scalar_cutoff_hessian_exact
#print axioms majorana_cutoff_hessian_exact

end SAQG.Quantum.RotatingCutoff
