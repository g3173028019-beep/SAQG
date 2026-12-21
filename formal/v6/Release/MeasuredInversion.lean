import Release.AtomicInversion
import Release.CompactInversion
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Arbitrary gapped measured clamped probability laws admit a positive
released inverse spectrum. The proof uses actual floor-bin pushes, with an
explicit vanishing admixture to remove zero weights in finite resolutions. -/
namespace SAQG.Release.MeasuredInversion
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
noncomputable section

variable {a : ℝ}

/-- Normalized inverse mass, clipped only outside the asserted support. -/
def reciprocalCoordinate (a y : ℝ) : ℝ := min 1 (max 0 (a/y))

private theorem reciprocalCoordinate_nonneg (a y : ℝ) : 0 ≤ reciprocalCoordinate a y :=
  le_min zero_le_one (le_max_left _ _)

private theorem reciprocalCoordinate_le_one (a y : ℝ) : reciprocalCoordinate a y ≤ 1 :=
  min_le_left _ _

private theorem reciprocalCoordinate_on_gap (ha : 0 < a) {y : ℝ} (hy : a ≤ y) :
    reciprocalCoordinate a y = a/y := by
  have hp := ha.trans_le hy
  unfold reciprocalCoordinate
  rw [max_eq_right (div_nonneg ha.le hp.le), min_eq_right ((div_le_one₀ hp).mpr hy)]

private theorem reciprocalCoordinate_measurable (a : ℝ) : Measurable (reciprocalCoordinate a) := by
  unfold reciprocalCoordinate
  fun_prop

private def binOfNat (n k : ℕ) : Fin (n+1) := Fin.rev ⟨min n k, Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- The floor bins are measurable, including the truncation outside the physical gap. -/
def bin (a : ℝ) (n : ℕ) (y : ℝ) : Fin (n+1) :=
  binOfNat n ⌊(n:ℝ)*reciprocalCoordinate a y⌋₊

theorem bin_measurable (a : ℝ) (n : ℕ) : Measurable (bin a n) :=
  (measurable_of_countable (binOfNat n)).comp
    (Nat.measurable_floor.comp (measurable_const.mul (reciprocalCoordinate_measurable a)))

def gridR (n : ℕ) (i : Fin (n+1)) : ℝ := ((i.rev.val:ℝ)+1)/((n:ℝ)+1)

private theorem gridR_pos (n : ℕ) (i : Fin (n+1)) : 0 < gridR n i := by
  unfold gridR
  positivity

private theorem gridR_le_one (n : ℕ) (i : Fin (n+1)) : gridR n i ≤ 1 := by
  have hi : i.rev.val ≤ n := Nat.le_of_lt_succ i.rev.isLt
  exact (div_le_one₀ (by positivity)).mpr (by exact_mod_cast Nat.add_le_add_right hi 1)

private theorem gridR_strictAnti (n : ℕ) : StrictAnti (gridR n) := by
  intro i j hij
  have hij' : j.rev.val < i.rev.val := Fin.rev_lt_rev.mpr hij
  unfold gridR
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast Nat.add_lt_add_right hij' 1)

theorem gridR_of_bin (a : ℝ) (n : ℕ) (y : ℝ) :
    gridR n (bin a n y) = ((⌊(n:ℝ)*reciprocalCoordinate a y⌋₊:ℝ)+1)/((n:ℝ)+1) := by
  have hle : (n:ℝ)*reciprocalCoordinate a y ≤ n :=
    (mul_le_mul_of_nonneg_left (reciprocalCoordinate_le_one a y) (by positivity)).trans_eq (mul_one _)
  have hf : ⌊(n:ℝ)*reciprocalCoordinate a y⌋₊ ≤ n := Nat.floor_le_of_le hle
  simp [gridR,bin,binOfNat,min_eq_right hf]

theorem gridR_error (a : ℝ) (n : ℕ) (y : ℝ) :
    |gridR n (bin a n y)-reciprocalCoordinate a y| ≤ 1/((n:ℝ)+1) := by
  let u := reciprocalCoordinate a y
  have hu := reciprocalCoordinate_nonneg a y
  have hU := reciprocalCoordinate_le_one a y
  have hf := Nat.floor_le (show 0 ≤ (n:ℝ)*u by positivity)
  have ht := Nat.lt_floor_add_one ((n:ℝ)*u)
  rw [gridR_of_bin, abs_le]
  have hN : 0 < (n:ℝ)+1 := by positivity
  change -(1/((n:ℝ)+1)) ≤ ((⌊(n:ℝ)*u⌋₊:ℝ)+1)/((n:ℝ)+1)-u ∧
    ((⌊(n:ℝ)*u⌋₊:ℝ)+1)/((n:ℝ)+1)-u ≤ 1/((n:ℝ)+1)
  have hL : ((n:ℝ)+1)*u-1 ≤ (⌊(n:ℝ)*u⌋₊:ℝ)+1 := by
    change 0 ≤ u at hu
    change u ≤ 1 at hU
    linarith
  have hR : (⌊(n:ℝ)*u⌋₊:ℝ)+1 ≤ ((n:ℝ)+1)*u+1 := by
    change 0 ≤ u at hu
    linarith
  have hll := (div_le_div_iff_of_pos_right hN).2 hL
  have hrr := (div_le_div_iff_of_pos_right hN).2 hR
  rw [sub_div, mul_div_cancel_left₀ _ hN.ne'] at hll
  have hsum : (((n:ℝ)+1)*u+1)/((n:ℝ)+1) = u+1/((n:ℝ)+1) := by
    rw [add_div, mul_div_cancel_left₀ _ hN.ne']
  rw [hsum] at hrr
  constructor <;> linarith

theorem gridR_tendsto (a y : ℝ) :
    Tendsto (fun n => gridR n (bin a n y)) atTop (𝓝 (reciprocalCoordinate a y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
    simpa only [Real.norm_eq_abs] using gridR_error a n y)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))

def mass (a : ℝ) (n : ℕ) (i : Fin (n+1)) : ℝ := a/gridR n i

theorem mass_gap (ha : 0 < a) (n : ℕ) (i : Fin (n+1)) : a ≤ mass a n i := by
  dsimp [mass]
  calc a = a/1 := (div_one _).symm
    _ ≤ a/gridR n i := div_le_div_of_nonneg_left ha.le (gridR_pos n i) (gridR_le_one n i)

private theorem mass_strictMono (ha : 0 < a) (n : ℕ) : StrictMono (mass a n) :=
  fun _ j hij => div_lt_div_of_pos_left ha (gridR_pos n j) (gridR_strictAnti n hij)

def bins (P : Measure ℝ) (a : ℝ) (n : ℕ) : Measure (Fin (n+1)) :=
  Measure.map (bin a n) P

private instance bins_prob (P : Measure ℝ) [IsProbabilityMeasure P] (a : ℝ) (n : ℕ) :
    IsProbabilityMeasure (bins P a n) := by
  delta bins
  infer_instance

def cellWeight (P : Measure ℝ) (a : ℝ) (n : ℕ) (i : Fin (n+1)) : ℝ :=
  (bins P a n).real {i}

private theorem cellWeight_nonneg (P : Measure ℝ) (a : ℝ) (n : ℕ) (i : Fin (n+1)) :
    0 ≤ cellWeight P a n i := ENNReal.toReal_nonneg

theorem cell_expectation (P : Measure ℝ) [IsProbabilityMeasure P] (a : ℝ) (n : ℕ)
    (f : Fin (n+1) → ℝ) :
    (∑ i, cellWeight P a n i*f i) = ∫ y, f (bin a n y) ∂P := by
  have hf : Integrable f (bins P a n) := by
    rw [← integrableOn_univ]
    exact IntegrableOn.of_finite finite_univ
  calc
    _ = ∫ i, f i ∂bins P a n := by rw [integral_fintype hf]; rfl
    _ = _ := integral_map (bin_measurable a n).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable

private theorem cellWeight_sum (P : Measure ℝ) [IsProbabilityMeasure P] (a : ℝ) (n : ℕ) :
    ∑ i, cellWeight P a n i = 1 := by
  simpa using cell_expectation P a n (fun _ => 1)

def mix (n : ℕ) : ℝ := 1/((n:ℝ)+2)

private theorem mix_pos (n : ℕ) : 0 < mix n := by unfold mix; positivity

private theorem mix_le_one (n : ℕ) : mix n ≤ 1 := by
  unfold mix
  refine (div_le_one₀ (by positivity)).mpr ?_
  linarith [show 0 ≤ (n:ℝ) by positivity]

private theorem mix_tendsto : Tendsto mix atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp
    (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0)
  simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using h

/-- A vanishing uniform component makes every line strictly positive. -/
def weight (P : Measure ℝ) (a : ℝ) (n : ℕ) (i : Fin (n+1)) : ℝ :=
  (1-mix n)*cellWeight P a n i + mix n/((n:ℝ)+1)

theorem weight_pos (P : Measure ℝ) (a : ℝ) (n : ℕ) (i : Fin (n+1)) :
    0 < weight P a n i :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (mix_le_one n)) (cellWeight_nonneg P a n i))
    (div_pos (mix_pos n) (by positivity))

theorem weight_sum (P : Measure ℝ) [IsProbabilityMeasure P] (a : ℝ) (n : ℕ) :
    ∑ i, weight P a n i = 1 := by
  simp only [weight,Finset.sum_add_distrib,← Finset.mul_sum,cellWeight_sum P,
    mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  field_simp [(show 0 < (n:ℝ)+1 by positivity).ne']
  ring

/-- This is exactly the earlier saturated finite inversion input. There is
no independent reserve hidden in the regularization of occupied bins. -/
def quadrature (P : Measure ℝ) [IsProbabilityMeasure P] (ha : 0 < a) (n : ℕ) :
    AtomicInversion.Atomic n where
  mass := mass a n
  line := fun i => weight P a n i*mass a n i
  reserve := 0
  ordered := mass_strictMono ha n
  mass_pos := fun i => ha.trans_le (mass_gap ha n i)
  line_pos := fun i => mul_pos (weight_pos P a n i) (ha.trans_le (mass_gap ha n i))
  reserve_nonneg := le_rfl
  norm := by
    rw [zero_add, ← weight_sum P a n]
    apply Finset.sum_congr rfl
    intro i _
    have hp := ha.trans_le (mass_gap ha n i)
    field_simp [hp.ne']

def shearKernel (y z : ℝ) : ℝ := y/(y+z)

private theorem shearKernel_mem {y z : ℝ} (hy : 0 < y) (hz : 0 ≤ z) :
    shearKernel y z ∈ Icc (0:ℝ) 1 := by
  have hp : 0 < y+z := by linarith
  exact ⟨div_nonneg hy.le hp.le, (div_le_one₀ hp).mpr (by linarith)⟩

private def gridKernel (a z : ℝ) (n : ℕ) (i : Fin (n+1)) : ℝ :=
  shearKernel (mass a n i) z

private theorem bin_kernel_tendsto (ha : 0 < a) {z y : ℝ} (hz : 0 ≤ z) (hy : a ≤ y) :
    Tendsto (fun n => gridKernel a z n (bin a n y)) atTop (𝓝 (shearKernel y z)) := by
  have hU := reciprocalCoordinate_nonneg a y
  have hp : 0 < a+z*reciprocalCoordinate a y := add_pos_of_pos_of_nonneg ha (mul_nonneg hz hU)
  have ht := (tendsto_const_nhds (x:=a)).div
    ((gridR_tendsto a y).const_mul z |>.const_add a) hp.ne'
  have hi : a/(a+z*reciprocalCoordinate a y) = shearKernel y z := by
    rw [reciprocalCoordinate_on_gap ha hy]
    have hY := ha.trans_le hy
    have h₁ : 0 < y+z := by linarith
    have h₂ : 0 < a+z*(a/y) := by
      exact add_pos_of_pos_of_nonneg ha (mul_nonneg hz (div_nonneg ha.le hY.le))
    unfold shearKernel
    field_simp [hY.ne',h₁.ne',h₂.ne']
  rw [hi] at ht
  apply ht.congr'
  filter_upwards with n
  let i := bin a n y
  have hr := gridR_pos n i
  have hm := ha.trans_le (mass_gap ha n i)
  have h₁ : 0 < mass a n i+z := by linarith
  have h₂ : 0 < a+z*gridR n i := add_pos_of_pos_of_nonneg ha (mul_nonneg hz hr.le)
  change a/(a+z*gridR n i) = (mass a n i)/(mass a n i+z)
  unfold mass at *
  field_simp [hr.ne',h₁.ne',h₂.ne']

/-- The actual finite clamped responses converge on each positive Euclidean
parameter, by dominated convergence on the original measured law. -/
theorem quadrature_response_tendsto (P : Measure ℝ) [IsProbabilityMeasure P] (ha : 0 < a)
    (hgap : ∀ᵐ y ∂P, a ≤ y) (z : ℝ) (hz : 0 ≤ z) :
    Tendsto (fun n => AtomicInversion.clamped (quadrature P ha n) (-z)) atTop
      (𝓝 (∫ y, shearKernel y z ∂P)) := by
  let g (n : ℕ) (y : ℝ) := gridKernel a z n (bin a n y)
  have hg (n : ℕ) : Measurable (g n) :=
    (measurable_of_countable (gridKernel a z n)).comp (bin_measurable a n)
  have hdom (n : ℕ) (y : ℝ) : ‖g n y‖ ≤ 1 := by
    have h := shearKernel_mem (ha.trans_le (mass_gap ha n (bin a n y))) hz
    exact (abs_of_nonneg h.1).trans_le h.2
  have hI : Tendsto (fun n => ∫ y, g n y ∂P) atTop (𝓝 (∫ y, shearKernel y z ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hg n).aestronglyMeasurable) (integrable_const 1)
      (fun n => Filter.Eventually.of_forall (hdom n))
      (hgap.mono (fun _ hy => bin_kernel_tendsto ha hz hy))
  let B (n : ℕ) := (∑ i, gridKernel a z n i)/((n:ℝ)+1)
  have hb (n : ℕ) : 0 ≤ B n ∧ B n ≤ 1 := by
    have hN : 0 < (n:ℝ)+1 := by positivity
    have hn (i : Fin (n+1)) := shearKernel_mem (ha.trans_le (mass_gap ha n i)) hz
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun i _ => (hn i).1) hN.le
    · apply (div_le_one₀ hN).mpr
      calc
        _ ≤ ∑ i : Fin (n+1), (1:ℝ) := Finset.sum_le_sum (fun i _ => (hn i).2)
        _ = _ := by simp
  have hb0 : Tendsto (fun n => mix n*B n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) mix_tendsto
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mix_pos n).le (hb n).1)]
    simpa using mul_le_mul_of_nonneg_left (hb n).2 (mix_pos n).le
  have ht := ((tendsto_const_nhds (x:=(1:ℝ))).sub mix_tendsto).mul hI |>.add hb0
  simp only [sub_zero,one_mul,add_zero] at ht
  apply ht.congr'
  filter_upwards with n
  have he : AtomicInversion.clamped (quadrature P ha n) (-z) =
      ∑ i, weight P a n i*gridKernel a z n i := by
    change 0 + ∑ i, weight P a n i*mass a n i/(mass a n i-(-z)) = _
    simp [gridKernel,shearKernel, mul_div_assoc]
  rw [he, ← cell_expectation P a n (gridKernel a z n)]
  simp only [weight,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  unfold B
  ring

/-- The measured clamped response of the supplied positive probability law.
This is Dynamics.Shear.response for that law, without an independent reserve. -/
def measuredK (P : Measure ℝ) (F z : ℝ) : ℝ :=
  F*z*∫ y, shearKernel y z ∂P

private theorem measuredKernel_integrable (P : Measure ℝ) [IsProbabilityMeasure P]
    (ha : 0 < a) (hgap : ∀ᵐ y ∂P, a ≤ y) {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun y => shearKernel y z) P := by
  have h : Measurable (fun y => shearKernel y z) := by unfold shearKernel; fun_prop
  apply Integrable.of_bound h.aestronglyMeasurable 1
  filter_upwards [hgap] with y hy
  have hp := shearKernel_mem (ha.trans_le hy) hz
  simpa only [Real.norm_eq_abs,abs_of_nonneg hp.1] using hp.2

theorem measuredK_pos (P : Measure ℝ) [IsProbabilityMeasure P] (ha : 0 < a)
    (hgap : ∀ᵐ y ∂P, a ≤ y) {F z : ℝ} (hF : 0 < F) (hz : 0 < z) :
    0 < measuredK P F z := by
  have hpos : 0 < a+z := by linarith
  have hle : shearKernel a z ≤ ∫ y, shearKernel y z ∂P := by
    calc
      _ = ∫ _ : ℝ, shearKernel a z ∂P := by simp
      _ ≤ _ := by
        apply integral_mono_ae (integrable_const _) (measuredKernel_integrable P ha hgap hz.le)
        filter_upwards [hgap] with y hy
        have hp : 0 < y+z := by linarith
        unfold shearKernel
        rw [div_le_div_iff₀ hpos hp]
        nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hy)]
  exact mul_pos (mul_pos hF hz) ((div_pos ha hpos).trans_le hle)

/-- No atomicity or physical tail law is assumed for P. The continuum
released positive measure is derived from the measured response itself.
The compact boundary atom is zero if actual K diverges at high energy. -/
theorem measured_positive_inverse (P : Measure ℝ) [IsProbabilityMeasure P] (ha : 0 < a)
    (hgap : ∀ᵐ y ∂P, a ≤ y) (F : ℝ) (hF : 0 < F) :
    ∃ d : ℝ, ∃ N : Measure ℝ, 0 ≤ d ∧ (∀ᵐ y ∂N, a ≤ y) ∧
      (∀ z > 0, Integrable (fun y : ℝ => (y+z)⁻¹) N ∧
        (measuredK P F z)⁻¹ = d+(F*z)⁻¹+∫ y, (y+z)⁻¹ ∂N) ∧
      (Tendsto (measuredK P F) atTop atTop → d = 0) := by
  let A n := quadrature P ha n
  let Kₙ (n : ℕ) (z : ℝ) := F*z*AtomicInversion.clamped (A n) (-z)
  let dₙ n := AtomicInversion.instantaneous (A n) F
  have hA n := AtomicInversion.released_positive_atomic_measure (A n) F hF
  choose N hfin hsupport hEq using hA
  let Nₙ n : FiniteMeasure ℝ := ⟨N n,hfin n⟩
  have hp (n : ℕ) : ∀ᵐ y ∂(Nₙ n : Measure ℝ), a ≤ y :=
    (hsupport n).mono (fun _ hy => (mass_gap ha n 0).trans hy)
  have he n z (hz : 0 < z) : (Kₙ n z)⁻¹ = dₙ n+(F*z)⁻¹+
      ∫ y : ℝ, (y+z)⁻¹ ∂(Nₙ n : Measure ℝ) := hEq n z hz
  have ht (z : ℝ) (hz : 0 < z) : Tendsto (fun n => Kₙ n z) atTop (𝓝 (measuredK P F z)) :=
    (quadrature_response_tendsto P ha hgap z hz.le).const_mul (F*z)
  obtain ⟨M,_,hd,hs,hM⟩ :=
    CompactInversion.continuum_inverse_from_measured_K ha.le Kₙ (measuredK P F) F dₙ Nₙ
      (fun n => AtomicInversion.instantaneous_nonneg (A n) F hF) hp he ht
      (fun _ hz => (measuredK_pos P ha hgap hF hz).ne')
  refine ⟨CompactInversion.instantaneous ha.le M,
    CompactInversion.releasedMeasure ha.le M,hd,hs,hM,?_⟩
  intro hK
  exact CompactInversion.no_instantaneous_of_K_atTop ha.le M (measuredK P F) F hF hK
    (fun z hz => (hM z hz).2)

/-- The exact input interface already used for the dynamical mixed-pair
response. Normalization is the physical measured probability law. -/
theorem dynamics_shear_positive_inverse (P : SAQG.Full.Dynamics.PositiveShearMeasure)
    [IsProbabilityMeasure P.mu] (F : ℝ) (hF : 0 < F) :
    let K := fun z => F*z*P.response z
    ∃ d : ℝ, ∃ N : Measure ℝ, 0 ≤ d ∧ (∀ᵐ y ∂N, P.minGap ≤ y) ∧
      (∀ z > 0, Integrable (fun y : ℝ => (y+z)⁻¹) N ∧
        (K z)⁻¹ = d+(F*z)⁻¹+∫ y, (y+z)⁻¹ ∂N) ∧
      (Tendsto K atTop atTop → d = 0) :=
  measured_positive_inverse P.mu P.gap_pos P.gap F hF

#print axioms bin_measurable
#print axioms gridR_of_bin
#print axioms gridR_error
#print axioms gridR_tendsto
#print axioms mass_gap
#print axioms cell_expectation
#print axioms weight_pos
#print axioms weight_sum
#print axioms quadrature
#print axioms quadrature_response_tendsto
#print axioms measuredK_pos
#print axioms measured_positive_inverse
#print axioms dynamics_shear_positive_inverse

end
end SAQG.Release.MeasuredInversion
