import Dynamics.Shear
import Release.Boundary
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-! Finite constructive direction of the clamped/released spectral inversion.
The variable x is squared mass, so Euclidean z is -x. The atomic model is
not assumed to prove convergence of the continuum Bogoliubov/Stieltjes measure. -/
namespace SAQG.Release.AtomicInversion
open Polynomial Set Filter MeasureTheory
open scoped Topology BigOperators Function ENNReal
noncomputable section

/-- n+1 genuine positive clamped atoms, ordered and calibrated at zero.
aᵢ is the probability weight multiplied by its squared mass. -/
structure Atomic (n : ℕ) where
  mass : Fin (n+1) → ℝ
  line : Fin (n+1) → ℝ
  reserve : ℝ
  ordered : StrictMono mass
  mass_pos : ∀ i, 0 < mass i
  line_pos : ∀ i, 0 < line i
  reserve_nonneg : 0 ≤ reserve
  norm : reserve + ∑ i, line i/mass i = 1

variable {n : ℕ} (A : Atomic n)

def clamped (x : ℝ) : ℝ := A.reserve + ∑ i, A.line i/(A.mass i-x)

def slope (x : ℝ) : ℝ := ∑ i, A.line i/(A.mass i-x)^2

def numerator : ℝ[X] :=
  C A.reserve * (∏ i, (X-C (A.mass i))) -
      ∑ i, C (A.line i) * ∏ k ∈ Finset.univ.erase i, (X-C (A.mass k))

def denominator : ℝ[X] := ∏ i, (X-C (A.mass i))

abbrev notPole (x : ℝ) : Prop := ∀ i, x ≠ A.mass i

def released (F z : ℝ) : ℝ := (F*z*clamped A (-z))⁻¹

theorem clamped_at_zero : clamped A 0 = 1 := by
  simpa only [clamped, sub_zero] using A.norm

theorem clamped_hasDeriv (x : ℝ) (hx : notPole A x) :
    HasDerivAt (clamped A) (slope A x) x := by
  have hp (i : Fin (n+1)) : HasDerivAt (fun y => A.line i/(A.mass i-y))
      (A.line i/(A.mass i-x)^2) x := by
    have hn : A.mass i-x ≠ 0 := sub_ne_zero.mpr (hx i).symm
    have h := (hasDerivAt_const x (A.line i)).div ((hasDerivAt_id x).const_sub (A.mass i)) hn
    change HasDerivAt (fun y => A.line i/(A.mass i-y)) _ x at h
    simpa only [id_eq, zero_mul, mul_neg, mul_one, zero_sub, neg_neg] using h
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hp i)
  have hh := (hasDerivAt_const x A.reserve).add h
  change HasDerivAt (clamped A) _ x at hh
  simpa only [slope, zero_add] using hh

theorem slope_pos (x : ℝ) (hx : notPole A x) : 0 < slope A x := by
  apply Finset.sum_pos
  · intro i _
    exact div_pos (A.line_pos i) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hx i).symm))
  · exact Finset.univ_nonempty

private theorem no_pole_gap (i : Fin n) (x : ℝ)
    (hx : x ∈ Ioo (A.mass i.castSucc) (A.mass i.succ)) :
    notPole A x := by
  intro k hk
  rw [hk] at hx
  have hl := A.ordered.lt_iff_lt.mp hx.1
  have hr := A.ordered.lt_iff_lt.mp hx.2
  change i.val < k.val at hl
  change k.val < i.val+1 at hr
  omega

theorem clamped_strictMono_gap (i : Fin n) :
    StrictMonoOn (clamped A) (Ioo (A.mass i.castSucc) (A.mass i.succ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro x hx
    exact (clamped_hasDeriv A x (no_pole_gap A i x hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioo.interior_eq] at hx
    rw [(clamped_hasDeriv A x (no_pole_gap A i x hx)).deriv]
    exact slope_pos A x (no_pole_gap A i x hx)

private theorem notPole_above (x : ℝ) (hx : A.mass (Fin.last n) < x) :
    notPole A x := fun i hi =>
  (ne_of_gt ((A.ordered.monotone (Fin.le_last i)).trans_lt hx)) hi

theorem clamped_strictMono_last :
    StrictMonoOn (clamped A) (Ioi (A.mass (Fin.last n))) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x hx
    exact (clamped_hasDeriv A x (notPole_above A x hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioi.interior_eq] at hx
    rw [(clamped_hasDeriv A x (notPole_above A x hx)).deriv]
    exact slope_pos A x (notPole_above A x hx)

private theorem clamped_pos_below (x : ℝ) (hx : x < A.mass 0) : 0 < clamped A x := by
  have hsum : 0 < ∑ i, A.line i/(A.mass i-x) := by
    apply Finset.sum_pos
    · intro i _
      exact div_pos (A.line_pos i) (sub_pos.mpr (hx.trans_le (A.ordered.monotone (Fin.zero_le i))))
    · exact Finset.univ_nonempty
  exact add_pos_of_nonneg_of_pos A.reserve_nonneg hsum

private theorem denominator_at (x : ℝ) : (denominator A).eval x = ∏ i, (x-A.mass i) := by
  simp [denominator,eval_prod]

private theorem eval_finset_sum {ι : Type*} (p : ι → ℝ[X]) (u : Finset ι) (x : ℝ) :
    (∑ i ∈ u, p i).eval x = ∑ i ∈ u, (p i).eval x :=
  map_sum (Polynomial.evalRingHom x) p u

private theorem numerator_at (x : ℝ) :
    (numerator A).eval x = A.reserve*(∏ i, (x-A.mass i)) -
      ∑ i, A.line i * ∏ k ∈ Finset.univ.erase i, (x-A.mass k) := by
  simp [numerator, eval_prod, eval_finset_sum]

private theorem numerator_factor (x : ℝ) (hx : notPole A x) :
    (numerator A).eval x = clamped A x * (denominator A).eval x := by
  rw [numerator_at, denominator_at, clamped, add_mul, Finset.sum_mul, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase _ _ hi]
  field_simp [sub_ne_zero.mpr (hx i), sub_ne_zero.mpr (hx i).symm]
  ring

private theorem denominator_ne (x : ℝ) (hx : notPole A x) :
    (denominator A).eval x ≠ 0 := by
  rw [denominator_at]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hx i)

private theorem numerator_node (i : Fin (n+1)) :
    (numerator A).eval (A.mass i) =
      - A.line i * ∏ k ∈ Finset.univ.erase i, (A.mass i-A.mass k) := by
  classical
  rw [numerator_at]
  have hprod : ∏ k, (A.mass i-A.mass k) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact sub_self _
  have hsum : (∑ j, A.line j * ∏ k ∈ Finset.univ.erase j, (A.mass i-A.mass k)) =
      A.line i * ∏ k ∈ Finset.univ.erase i, (A.mass i-A.mass k) := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ i⟩) (sub_self _), mul_zero]
    · simp
  rw [hprod,hsum,mul_zero,zero_sub,neg_mul]

private theorem node_ne (i : Fin (n+1)) : (numerator A).eval (A.mass i) ≠ 0 := by
  rw [numerator_node]
  exact mul_ne_zero (neg_ne_zero.mpr (A.line_pos i).ne') (Finset.prod_ne_zero_iff.mpr
    fun j hj => sub_ne_zero.mpr (A.ordered.injective.ne (Finset.mem_erase.mp hj).1.symm))

private theorem adjacent_opposite (i : Fin n) :
    (numerator A).eval (A.mass i.castSucc) * (numerator A).eval (A.mass i.succ) < 0 := by
  classical
  let a := i.castSucc
  let b := i.succ
  change (numerator A).eval (A.mass a) * (numerator A).eval (A.mass b) < 0
  have hab : a < b := by
    change i.val < i.val + 1
    omega
  have habS := A.ordered hab
  let S := (Finset.univ.erase a).erase b
  have hA : ∏ k ∈ Finset.univ.erase a, (A.mass a-A.mass k) =
      (A.mass a-A.mass b) * ∏ k ∈ S, (A.mass a-A.mass k) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ b⟩)).symm
  have hB : ∏ k ∈ Finset.univ.erase b, (A.mass b-A.mass k) =
      (A.mass b-A.mass a) * ∏ k ∈ S, (A.mass b-A.mass k) := by
    have he : S = (Finset.univ.erase b).erase a := by
      ext j
      dsimp only [S]
      simp only [Finset.mem_erase]
      tauto
    rw [he]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ a⟩)).symm
  have hp : 0 < ∏ k ∈ S, (A.mass a-A.mass k)*(A.mass b-A.mass k) := by
    apply Finset.prod_pos
    intro k hk
    have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
    have hh : k < a ∨ b < k := by
      by_contra! hn
      have h1 : a.val ≤ k.val := hn.1
      have h2 : k.val ≤ b.val := hn.2
      have h3 : k.val ≠ a.val := fun h => hka (Fin.ext h)
      have h4 : k.val ≠ b.val := fun h => hkb (Fin.ext h)
      have hs : b.val = a.val+1 := rfl
      omega
    rcases hh with h | h
    · exact mul_pos (sub_pos.mpr (A.ordered h)) (sub_pos.mpr (A.ordered (h.trans hab)))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (A.ordered (hab.trans h))) (sub_neg.mpr (A.ordered h))
  rw [Finset.prod_mul_distrib] at hp
  rw [numerator_node,numerator_node,hA,hB]
  have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr habS) (sub_pos.mpr habS)
  calc
    _ = (A.line a*A.line b)*((A.mass a-A.mass b)*(A.mass b-A.mass a))*
        ((∏ k ∈ S, (A.mass a-A.mass k))*(∏ k ∈ S, (A.mass b-A.mass k))) := by ring
    _ < 0 := mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (A.line_pos a) (A.line_pos b)) hneg) hp

private theorem ivt_of_opposite (p : ℝ[X]) (a b : ℝ) (hab : a < b)
    (hprod : p.eval a * p.eval b < 0) :
    ∃ x ∈ Ioo a b, p.eval x = 0 := by
  have hne : p.eval a ≠ 0 ∧ p.eval b ≠ 0 := by
    constructor <;> intro h <;> simp [h] at hprod
  have hc := p.continuous.continuousOn (s:=Icc a b)
  have hex : 0 ∈ p.eval '' Icc a b := by
    rcases lt_or_gt_of_ne hne.1 with ha | ha
    · refine intermediate_value_Icc hab.le hc ⟨ha.le, ?_⟩
      exact le_of_lt (pos_of_mul_neg_left (by simpa only [mul_comm] using hprod) ha.le)
    · refine intermediate_value_Icc' hab.le hc ⟨?_, ha.le⟩
      exact le_of_lt (neg_of_mul_neg_left (by simpa only [mul_comm] using hprod) ha.le)
  obtain ⟨x,hx,hz⟩ := hex
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 (fun hh => hne.1 (hh ▸ hz)),
    lt_of_le_of_ne hx.2 (fun hh => hne.2 (hh ▸ hz))⟩, hz⟩

/-- Each adjoining pair of clamped poles encloses exactly one simple
released zero, obtained by IVT on the actual cleared numerator. -/
theorem gap_unique_zero (i : Fin n) :
    ∃! x : ℝ, x ∈ Ioo (A.mass i.castSucc) (A.mass i.succ) ∧ clamped A x = 0 := by
  have hh : i.castSucc < i.succ := by change i.val < i.val + 1; omega
  obtain ⟨x,hx,hz⟩ := ivt_of_opposite (numerator A) _ _ (A.ordered hh) (adjacent_opposite A i)
  have hz' := hz
  rw [numerator_factor A x (no_pole_gap A i x hx), mul_eq_zero] at hz'
  have hG := hz'.resolve_right (denominator_ne A x (no_pole_gap A i x hx))
  refine ⟨x, ⟨hx,hG⟩, ?_⟩
  intro y hy
  exact (clamped_strictMono_gap A i).injOn hy.1 hx (hy.2.trans hG.symm)

/-- The last finite gap has no extra zero for a saturated atomic response:
a positive kinetic reserve is genuinely needed to obtain N rather than
N−1 released massive poles. -/
theorem no_last_zero_saturated (hreserve : A.reserve = 0) (x : ℝ)
    (hx : A.mass (Fin.last n) < x) : clamped A x < 0 := by
  rw [clamped,hreserve,zero_add]
  apply Finset.sum_neg
  · intro i _
    exact div_neg_of_pos_of_neg (A.line_pos i)
      (sub_neg.mpr ((A.ordered.monotone (Fin.le_last i)).trans_lt hx))
  · exact Finset.univ_nonempty

private theorem last_node_neg : (numerator A).eval (A.mass (Fin.last n)) < 0 := by
  rw [numerator_node]
  apply mul_neg_of_neg_of_pos (neg_lt_zero.mpr (A.line_pos _))
  apply Finset.prod_pos
  intro k hk
  have hn := (Finset.mem_erase.mp hk).1
  exact sub_pos.mpr (A.ordered (lt_of_le_of_ne (Fin.le_last k) hn))

private theorem far_clamped_pos (hr : 0 < A.reserve) :
    ∃ x, A.mass (Fin.last n) < x ∧ 0 < clamped A x := by
  let L : ℝ := ∑ i, A.line i
  let B := 1+L/A.reserve
  let x := A.mass (Fin.last n)+B
  have hL : 0 < L := Finset.sum_pos (fun i _ => A.line_pos i) Finset.univ_nonempty
  have hB : 0 < B := by dsimp [B]; positivity
  have hs : A.mass (Fin.last n) < x := by dsimp [x]; linarith
  have he (i : Fin (n+1)) : A.line i/(x-A.mass i) ≤ A.line i/B :=
    div_le_div_of_nonneg_left (A.line_pos i).le hB (by dsimp [x]; linarith [A.ordered.monotone (Fin.le_last i)])
  have hsum : (∑ i, A.line i/(x-A.mass i)) ≤ L/B := by
    calc
      _ ≤ ∑ i, A.line i/B := Finset.sum_le_sum (fun i _ => he i)
      _ = _ := (Finset.sum_div _ _ _).symm
  have hbnd : L/B < A.reserve := by
    apply (div_lt_iff₀ hB).mpr
    dsimp [B]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hr.ne']
    linarith
  refine ⟨x,hs,?_⟩
  unfold clamped
  have h : (∑ i, A.line i/(A.mass i-x)) = -(∑ i, A.line i/(x-A.mass i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show A.mass i-x = -(x-A.mass i) by ring, div_neg]
  rw [h]
  linarith

/-- A positive reserve creates exactly the additional massive pole above the
last clamped squared mass, as assumed in the finite-resolution discussion. -/
theorem last_unique_zero_reserved (hr : 0 < A.reserve) :
    ∃! x : ℝ, A.mass (Fin.last n) < x ∧ clamped A x = 0 := by
  obtain ⟨y,hy,hGy⟩ := far_clamped_pos A hr
  have hM : 0 < (denominator A).eval y := by
    rw [denominator_at]
    apply Finset.prod_pos
    intro i _
    exact sub_pos.mpr ((A.ordered.monotone (Fin.le_last i)).trans_lt hy)
  have hQ : 0 < (numerator A).eval y := by
    rw [numerator_factor A y (notPole_above A y hy)]
    exact mul_pos hGy hM
  obtain ⟨x,hx,hz⟩ := ivt_of_opposite (numerator A) _ _ hy
    (mul_neg_of_neg_of_pos (last_node_neg A) hQ)
  have hz' := hz
  rw [numerator_factor A x (notPole_above A x hx.1), mul_eq_zero] at hz'
  have hG := hz'.resolve_right (denominator_ne A x (notPole_above A x hx.1))
  refine ⟨x, ⟨hx.1,hG⟩, ?_⟩
  intro w hw
  exact (clamped_strictMono_last A).injOn hw.1 hx.1 (hw.2.trans hG.symm)

#print axioms clamped_at_zero
#print axioms clamped_hasDeriv
#print axioms slope_pos
#print axioms clamped_strictMono_gap
#print axioms gap_unique_zero
#print axioms no_last_zero_saturated
#print axioms last_unique_zero_reserved

private def rootProduct {ι : Type*} [Fintype ι] (s : ι → ℝ) : ℝ[X] :=
  ∏ i, (X-C (s i))

private def rootCofactor {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (i : ι) : ℝ[X] :=
  ∏ j ∈ Finset.univ.erase i, (X-C (s j))

private theorem rootProduct_monic {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    (rootProduct s).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

private theorem rootProduct_degree {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    (rootProduct s).natDegree = Fintype.card ι := by
  unfold rootProduct
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

private theorem rootCofactor_degree {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (i : ι) :
    (rootCofactor s i).natDegree = Fintype.card ι - 1 := by
  unfold rootCofactor
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

private theorem eval_rootProduct {ι : Type*} [Fintype ι] (s : ι → ℝ) (x : ℝ) :
    (rootProduct s).eval x = ∏ i, (x-s i) := by
  simp [rootProduct,eval_prod]

private theorem rootProduct_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) (i : ι) : rootProduct s = (X-C (s i))*rootCofactor s i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

private theorem cofactor_eval_at_wrong_root {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) {i j : ι} (hij : i ≠ j) : (rootCofactor s j).eval (s i) = 0 := by
  unfold rootCofactor
  rw [eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) ?_
  simp

private theorem rootProduct_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℝ) (i : ι) :
    HasDerivAt (rootProduct s).eval ((rootCofactor s i).eval (s i)) (s i) := by
  rw [rootProduct_split s i]
  have h := ((hasDerivAt_id (s i)).sub_const (s i)).mul
    ((rootCofactor s i).hasDerivAt (s i))
  change HasDerivAt (fun x => (x-s i)*(rootCofactor s i).eval x) _ (s i) at h
  simpa only [id_eq, sub_self, one_mul, zero_mul, add_zero, eval_mul, eval_sub, eval_X, eval_C] using h

private theorem numerator_ne_zero : numerator A ≠ 0 := by
  intro h
  exact node_ne A (0 : Fin (n+1)) (by simp [h])

private theorem numerator_degree_bound :
    (numerator A).natDegree ≤ n+1 := by
  have hS : (∑ i, C (A.line i) * rootCofactor A.mass i).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw [rootCofactor_degree]; simp)
  change (C A.reserve * rootProduct A.mass -
    ∑ i, C (A.line i) * rootCofactor A.mass i).natDegree ≤ n+1
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (natDegree_C_mul_le _ _).trans (by rw [rootProduct_degree]; simp)
  · exact hS.trans (by omega)

private theorem numerator_degree_saturated (hr : A.reserve = 0) :
    (numerator A).natDegree ≤ n := by
  change (C A.reserve * rootProduct A.mass -
    ∑ i, C (A.line i) * rootCofactor A.mass i).natDegree ≤ n
  rw [hr, C_0, zero_mul, zero_sub, natDegree_neg]
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by rw [rootCofactor_degree]; simp)

/-- Once the real zeros fill the degree bound, the exact entire polynomial
factors into the interlaced linear factors. This also excludes complex
or hidden extra zeros in the atomic inversion. -/
theorem factor_from_simple_zeros {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (hs : Function.Injective s) (hz : ∀ i, (numerator A).eval (s i) = 0)
    (hd : (numerator A).natDegree ≤ Fintype.card ι) :
    ∃ c : ℝ, c ≠ 0 ∧ numerator A = C c * rootProduct s := by
  classical
  have hDiv : rootProduct s ∣ numerator A :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hs) fun i =>
      (dvd_iff_isRoot).mpr (hz i)
  obtain ⟨p,hp⟩ := hDiv
  have hn := numerator_ne_zero A
  have hp₀ : p ≠ 0 := fun he => hn (by simp [hp,he])
  have hD := natDegree_mul (rootProduct_monic s).ne_zero hp₀
  rw [← hp, rootProduct_degree] at hD
  have hdeg : p.natDegree = 0 := by omega
  have hconst := eq_C_of_natDegree_eq_zero hdeg
  refine ⟨p.coeff 0, ?_, ?_⟩
  · intro hz₀
    exact hp₀ (by rw [hconst,hz₀,C_0])
  · calc
      numerator A = rootProduct s * p := hp
      _ = rootProduct s * C (p.coeff 0) := congrArg (fun v => rootProduct s * v) hconst
      _ = _ := mul_comm _ _

private theorem simple_fraction_numerator {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (s : ι → ℝ) (hs : Function.Injective s) (p : ℝ[X]) (hd : p.natDegree ≤ Fintype.card ι) :
    ∃ d : ℝ, ∃ c : ι → ℝ,
      p = C d * rootProduct s + ∑ i, C (c i)*rootCofactor s i := by
  obtain ⟨q,r,hr,he⟩ := eq_quo_mul_prod_add_sum_rem_mul_prod
    (s:=Finset.univ) p (fun _ _ => monic_X_sub_C _) (by
      simpa only [Finset.coe_univ, Set.pairwise_univ] using pairwise_coprime_X_sub_C hs)
  have hr' (i : ι) : r i = C ((r i).coeff 0) := by
    apply eq_C_of_natDegree_le_zero
    have hi := hr i (Finset.mem_univ i)
    rw [degree_X_sub_C] at hi
    by_cases h0 : r i = 0
    · simp [h0]
    · have hlt : (r i).natDegree < 1 := (natDegree_lt_iff_degree_lt h0).mpr (by simpa using hi)
      omega
  let R : ℝ[X] := ∑ i, C ((r i).coeff 0) * rootCofactor s i
  have hEq : p = q*rootProduct s+R := by
    calc
      p = q*rootProduct s + ∑ i, r i * rootCofactor s i := he
      _ = _ := by
        change _ = q*rootProduct s + ∑ i, C ((r i).coeff 0)*rootCofactor s i
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun t => t*rootCofactor s i) (hr' i)
  have hR : R.natDegree ≤ Fintype.card ι-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw [rootCofactor_degree])
  have hLt : R.degree < (rootProduct s).degree := by
    rw [degree_eq_natDegree (rootProduct_monic s).ne_zero, rootProduct_degree]
    exact degree_le_natDegree.trans_lt (by
      exact_mod_cast (show R.natDegree < Fintype.card ι from
        hR.trans_lt (Nat.sub_lt Fintype.card_pos zero_lt_one)))
  have hq := (div_modByMonic_unique (f:=p) q R (rootProduct_monic s) ⟨by
    rw [hEq, mul_comm (rootProduct s) q, add_comm], hLt⟩).1
  have hqd : q.natDegree = 0 := by
    rw [← hq, natDegree_divByMonic p (rootProduct_monic s), rootProduct_degree]
    exact Nat.sub_eq_zero_of_le hd
  refine ⟨q.coeff 0,fun i => (r i).coeff 0, ?_⟩
  exact hEq.trans (congrArg (fun v => v*rootProduct s+R) (eq_C_of_natDegree_eq_zero hqd))

private def augmented {ι : Type*} (r : ι → ℝ) : Option ι → ℝ
  | none => 0
  | some i => r i

private theorem augmented_injective {ι : Type*} (r : ι → ℝ)
    (hr : Function.Injective r) (hp : ∀ i, 0 < r i) : Function.Injective (augmented r) := by
  intro i j h
  cases i <;> cases j
  · rfl
  · exact ((hp _).ne' h.symm).elim
  · exact ((hp _).ne' h).elim
  · exact congrArg some (hr h)

private theorem augmented_factor {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    rootProduct (augmented r) = X * rootProduct r := by
  unfold rootProduct
  rw [Fintype.prod_option]
  simp [augmented]

private theorem notPole_eventually (x : ℝ) (hx : notPole A x) :
    ∀ᶠ y in 𝓝 x, notPole A y := by
  exact eventually_all.mpr (fun i => isOpen_ne.mem_nhds (hx i))

private def effectiveSlope {ι : Type*} (r : ι → ℝ) : Option ι → ℝ
  | none => 1
  | some i => r i * slope A (r i)

private theorem effectiveSlope_pos {ι : Type*} (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hn : ∀ i, notPole A (r i)) (i : Option ι) :
    0 < effectiveSlope A r i := by
  cases i with
  | none => exact zero_lt_one
  | some i => exact mul_pos (hr i) (slope_pos A _ (hn i))

private theorem augmented_residue_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (β : ℝ) (hfac : numerator A = C β*rootProduct r)
    (hrn : ∀ i, notPole A (r i)) (hrz : ∀ i, clamped A (r i) = 0) (i : Option ι) :
    β*(rootCofactor (augmented r) i).eval (augmented r i) =
      effectiveSlope A r i * (denominator A).eval (augmented r i) := by
  let t := augmented r i
  have ht : notPole A t := by
    cases i with
    | none => exact fun j => (A.mass_pos j).ne
    | some j => exact hrn j
  have hder := (((hasDerivAt_id t).mul (clamped_hasDeriv A t ht)).mul
    ((denominator A).hasDerivAt t))
  change HasDerivAt (fun x => x*clamped A x*(denominator A).eval x) _ t at hder
  have hder' : HasDerivAt (fun x => x*clamped A x*(denominator A).eval x)
      (effectiveSlope A r i*(denominator A).eval t) t := by
    cases i with
    | none => simpa [t, augmented, effectiveSlope, clamped_at_zero A] using hder
    | some j => simpa [t, augmented, effectiveSlope, hrz j] using hder
  have hP := (rootProduct_hasDerivAt (augmented r) i).const_mul β
  have hEq : (fun x => β*(rootProduct (augmented r)).eval x) =ᶠ[𝓝 t]
      (fun x => x*clamped A x*(denominator A).eval x) := by
    filter_upwards [notPole_eventually A t ht] with x hx
    rw [augmented_factor, eval_mul, eval_X, mul_left_comm, ← eval_C_mul, ← hfac,
      numerator_factor A x hx, mul_assoc]
  exact hP.unique (hder'.congr_of_eventuallyEq hEq)

private theorem numerator_partial_data {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (F β : ℝ) (hF : 0 < F) (hβ : β ≠ 0)
    (hfac : numerator A = C β*rootProduct r)
    (hr : ∀ i, 0 < r i) (hinj : Function.Injective r)
    (hrn : ∀ i, notPole A (r i)) (hrz : ∀ i, clamped A (r i) = 0)
    (hcard : n+1 ≤ Fintype.card (Option ι)) :
    ∃ d : ℝ, C (-(F*β)⁻¹)*denominator A =
      C d * rootProduct (augmented r) +
        ∑ i, C (-(F * effectiveSlope A r i)⁻¹)*rootCofactor (augmented r) i := by
  let p := C (-(F*β)⁻¹)*denominator A
  have hp : p.natDegree ≤ Fintype.card (Option ι) := by
    apply (natDegree_C_mul_le _ _).trans
    change (rootProduct A.mass).natDegree ≤ _
    rw [rootProduct_degree]
    simpa using hcard
  obtain ⟨d,c,he⟩ := simple_fraction_numerator (augmented r) (augmented_injective r hinj hr) p hp
  have hc (i : Option ι) : c i = -(F*effectiveSlope A r i)⁻¹ := by
    let t := augmented r i
    let g := (rootCofactor (augmented r) i).eval t
    let m := (denominator A).eval t
    let a := effectiveSlope A r i
    have hR : β*g = a*m := augmented_residue_factor A r β hfac hrn hrz i
    have ha : 0 < a := effectiveSlope_pos A r hr hrn i
    have ht : notPole A t := by
      cases i with
      | none => exact fun j => (A.mass_pos j).ne
      | some j => exact hrn j
    have hm : m ≠ 0 := denominator_ne A t ht
    have hg : g ≠ 0 := fun h => (mul_ne_zero ha.ne' hm) (by rw [← hR,h,mul_zero])
    have heval := congrArg (Polynomial.eval t) he
    have hzero : (rootProduct (augmented r)).eval t = 0 := by
      rw [rootProduct_split (augmented r) i, eval_mul, eval_sub, eval_X, eval_C]
      change (t-t)*g = 0
      ring
    have hs : (∑ j : Option ι, c j*(rootCofactor (augmented r) j).eval t) = c i*g := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        rw [cofactor_eval_at_wrong_root (augmented r) hj.symm, mul_zero]
      · simp
    simp only [p, eval_add, eval_mul, eval_C, eval_finset_sum, hzero, mul_zero, zero_add, hs] at heval
    change -(F*β)⁻¹*m = c i*g at heval
    apply mul_right_cancel₀ hg
    rw [← heval]
    have hmg : m = β*g/a := (eq_div_iff ha.ne').mpr (by
      simpa only [mul_comm m a] using hR.symm)
    rw [hmg]
    change -(F*β)⁻¹*(β*g/a) = -(F*a)⁻¹*g
    field_simp [hF.ne',hβ,ha.ne']
  exact ⟨d, by simpa only [hc] using he⟩

#print axioms factor_from_simple_zeros

/-- The massive inverse pole weight, fixed by the true differentiated
factor rather than a free positive coefficient. -/
def inverseWeight (F r : ℝ) : ℝ := (F*r*slope A r)⁻¹

theorem inverseWeight_pos (F r : ℝ) (hF : 0 < F) (hr : 0 < r) (hn : notPole A r) :
    0 < inverseWeight A F r := inv_pos.mpr (by
      have := slope_pos A r hn
      positivity)

private theorem evaluated_partial_fractions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (F β d : ℝ) (hF : 0 < F) (hβ : β ≠ 0)
    (hfac : numerator A = C β * rootProduct r)
    (hr : ∀ i, 0 < r i)
    (he : C (-(F*β)⁻¹)*denominator A =
      C d * rootProduct (augmented r) +
        ∑ i, C (-(F * effectiveSlope A r i)⁻¹)*rootCofactor (augmented r) i)
    (z : ℝ) (hz : 0 < z) :
    released A F z = d + (F*z)⁻¹ + ∑ i, inverseWeight A F (r i)/(z+r i) := by
  let x := -z
  let b := augmented r
  let Q := (rootProduct b).eval x
  let M := (denominator A).eval x
  let c : Option ι → ℝ := fun i => -(F * effectiveSlope A r i)⁻¹
  have hx (i : Option ι) : x ≠ b i := by
    cases i with
    | none => exact (neg_lt_zero.mpr hz).ne
    | some i => exact ((neg_lt_zero.mpr hz).trans (hr i)).ne
  have hQ : Q ≠ 0 := by
    unfold Q
    rw [eval_rootProduct]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hx i)
  have hxp : x < A.mass 0 := (neg_lt_zero.mpr hz).trans (A.mass_pos 0)
  have hG := clamped_pos_below A x hxp
  have hxPol : notPole A x := fun i =>
    (hxp.trans_le (A.ordered.monotone (Fin.zero_le i))).ne
  have hM : M ≠ 0 := denominator_ne A x hxPol
  have hL : β * Q = x*(clamped A x*M) := by
    unfold Q M b
    rw [augmented_factor, eval_mul, eval_X, mul_left_comm β x,
      ← eval_C_mul, ← hfac, numerator_factor A x hxPol]
  have heval := congrArg (Polynomial.eval x) he
  simp only [eval_mul, eval_add, eval_C, eval_finset_sum] at heval
  change -(F*β)⁻¹*M = d*Q + ∑ i, c i*(rootCofactor b i).eval x at heval
  have hsum : (∑ i, c i*(rootCofactor b i).eval x) = (∑ i, c i/(x-b i))*Q := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hfac := congrArg (Polynomial.eval x) (rootProduct_split b i)
    simp only [eval_mul,eval_sub,eval_X,eval_C] at hfac
    change Q = (x-b i)*(rootCofactor b i).eval x at hfac
    rw [hfac]
    field_simp [sub_ne_zero.mpr (hx i)]
  have hratio : (-(F*β)⁻¹*M)/Q = d + ∑ i, c i/(x-b i) := by
    rw [heval, hsum, ← add_mul, mul_div_cancel_right₀ _ hQ]
  have hre : (-(F*β)⁻¹*M)/Q = released A F z := by
    calc
      _ = -(F*(β*Q))⁻¹*M := by field_simp [hF.ne',hβ,hQ]
      _ = -(F*(x*(clamped A x*M)))⁻¹*M := by rw [hL]
      _ = _ := by
        change -(F*((-z)*(clamped A (-z)*M)))⁻¹*M = (F*z*clamped A (-z))⁻¹
        field_simp [hF.ne',hz.ne',hG.ne',hM]
  rw [hre, Fintype.sum_option] at hratio
  rw [hratio, add_assoc]
  apply congrArg (fun u : ℝ => d+u)
  apply congrArg₂ (·+·)
  · change (-(F*1)⁻¹)/((-z)-0) = (F*z)⁻¹
    field_simp [hF.ne',hz.ne']
    ring
  · apply Finset.sum_congr rfl
    intro i _
    change (-(F*(r i*slope A (r i)))⁻¹)/(-z-r i) = (F*r i*slope A (r i))⁻¹/(z+r i)
    rw [show -z-r i = -(z+r i) by ring, div_neg, neg_div, neg_neg]
    ring_nf

private theorem clamped_ratio_infty (s a : ℝ) :
    Tendsto (fun z : ℝ => a/(z+s)) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right atTop s tendsto_id).const_div_atTop a

private theorem released_limit_reserved (F : ℝ) (hF : 0 < F) (hr : 0 < A.reserve) :
    Tendsto (released A F) atTop (𝓝 0) := by
  have hH : Tendsto (fun z : ℝ => clamped A (-z)) atTop (𝓝 A.reserve) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin (n+1))) (fun i _ =>
      clamped_ratio_infty (A.mass i) (A.line i))
    have ht := (tendsto_const_nhds (x:=A.reserve)).add h
    simpa only [clamped, sub_neg_eq_add, add_comm (A.mass _), Finset.sum_const_zero, add_zero] using ht
  have h := tendsto_inv_atTop_zero.mul ((hH.const_mul F).inv₀ (mul_ne_zero hF.ne' hr.ne'))
  rw [zero_mul] at h
  refine h.congr ?_
  intro z
  change z⁻¹*(F*clamped A (-z))⁻¹ = (F*z*clamped A (-z))⁻¹
  simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]

private theorem released_limit_saturated (F : ℝ) (hF : 0 < F) (hr : A.reserve = 0) :
    Tendsto (released A F) atTop (𝓝 ((F*∑ i, A.line i)⁻¹)) := by
  have hp : 0 < ∑ i, A.line i := Finset.sum_pos (fun i _ => A.line_pos i) Finset.univ_nonempty
  have hterm (i : Fin (n+1)) :
      Tendsto (fun z : ℝ => z*(A.line i/(z+A.mass i))) atTop (𝓝 (A.line i)) := by
    have ht := (tendsto_const_nhds (x := A.line i)).sub
      (clamped_ratio_infty (A.mass i) (A.mass i*A.line i))
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    field_simp [(add_pos hz (A.mass_pos i)).ne']
    ring
  have hS := tendsto_finsetSum (Finset.univ : Finset (Fin (n+1))) (fun i _ => hterm i)
  have h := (hS.const_mul F).inv₀ (mul_ne_zero hF.ne' hp.ne')
  refine h.congr ?_
  intro z
  change (F*∑ i, z*(A.line i/(z+A.mass i)))⁻¹ = (F*z*clamped A (-z))⁻¹
  rw [clamped,hr,zero_add]
  simp only [sub_neg_eq_add, add_comm (A.mass _), Finset.mul_sum, mul_assoc]

/-- No free high-frequency constant: it is zero for a positive kinetic
reserve, and strictly positive for a saturated nonempty finite spectrum. -/
def instantaneous (F : ℝ) : ℝ :=
  if A.reserve = 0 then (F*∑ i, A.line i)⁻¹ else 0

private theorem instant_identified {ι : Type*} [Fintype ι] (A : Atomic n) (F d : ℝ)
    (r : ι → ℝ) (hF : 0 < F)
    (h : ∀ z > 0, released A F z = d+(F*z)⁻¹+∑ i, inverseWeight A F (r i)/(z+r i)) :
    d = instantaneous A F := by
  have hp : Tendsto (fun z : ℝ => (F*z)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hF)
  have hS : Tendsto (fun z : ℝ => ∑ i, inverseWeight A F (r i)/(z+r i)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ =>
        clamped_ratio_infty (r i) (inverseWeight A F (r i)))
  have hd := ((tendsto_const_nhds (x := d)).add hp).add hS
  rw [add_zero,add_zero] at hd
  have hD : Tendsto (released A F) atTop (𝓝 d) := hd.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    exact (h z hz).symm)
  by_cases h0 : A.reserve = 0
  · rw [instantaneous, ite_eq_left h0]
    exact tendsto_nhds_unique hD (released_limit_saturated A F hF h0)
  · rw [instantaneous, ite_eq_right h0]
    exact tendsto_nhds_unique hD (released_limit_reserved A F hF (lt_of_le_of_ne A.reserve_nonneg (Ne.symm h0)))

theorem instantaneous_nonneg (F : ℝ) (hF : 0 < F) :
    0 ≤ instantaneous A F := by
  unfold instantaneous
  split
  · have hp : 0 < ∑ i, A.line i := Finset.sum_pos (fun i _ => A.line_pos i) Finset.univ_nonempty
    positivity
  · rfl

theorem saturated_instantaneous_pos (F : ℝ) (hF : 0 < F) (hr : A.reserve = 0) :
    0 < instantaneous A F := by
  rw [instantaneous, ite_eq_left hr]
  have hp : 0 < ∑ i, A.line i := Finset.sum_pos (fun i _ => A.line_pos i) Finset.univ_nonempty
  positivity

private def insideRoot (i : Fin n) : ℝ := (gap_unique_zero A i).exists.choose

private theorem insideRoot_spec (i : Fin n) :
    insideRoot A i ∈ Ioo (A.mass i.castSucc) (A.mass i.succ) ∧ clamped A (insideRoot A i) = 0 :=
  (gap_unique_zero A i).exists.choose_spec

private theorem insideRoot_strictMono : StrictMono (insideRoot A) := by
  intro i j hij
  have hl : i.succ ≤ j.castSucc := by
    change i.val+1 ≤ j.val
    exact Nat.succ_le_of_lt hij
  exact (insideRoot_spec A i).1.2.trans_le
    ((A.ordered.monotone hl).trans (insideRoot_spec A j).1.1.le)

private theorem insideRoot_pos (i : Fin n) : 0 < insideRoot A i :=
  (A.mass_pos i.castSucc).trans (insideRoot_spec A i).1.1

private theorem insideRoot_notPole (i : Fin n) : notPole A (insideRoot A i) :=
  no_pole_gap A i _ (insideRoot_spec A i).1

private def endRoot (hr : 0 < A.reserve) : ℝ := (last_unique_zero_reserved A hr).exists.choose

private theorem endRoot_spec (hr : 0 < A.reserve) :
    A.mass (Fin.last n) < endRoot A hr ∧ clamped A (endRoot A hr) = 0 :=
  (last_unique_zero_reserved A hr).exists.choose_spec

private theorem construct_D {m : ℕ} (r : Fin m → ℝ) (F : ℝ) (hF : 0 < F)
    (hri : Function.Injective r) (hr : ∀ i, 0 < r i)
    (hrn : ∀ i, notPole A (r i)) (hrz : ∀ i, clamped A (r i) = 0)
    (hdeg : (numerator A).natDegree ≤ m) (hhi : n ≤ m) :
    ∀ z > 0, released A F z =
      instantaneous A F+(F*z)⁻¹+∑ i, inverseWeight A F (r i)/(z+r i) := by
  have hnd (i : Fin m) : (numerator A).eval (r i) = 0 := by
    rw [numerator_factor A _ (hrn i),hrz i,zero_mul]
  obtain ⟨β,hβ,hfac⟩ := factor_from_simple_zeros A r hri hnd (by simpa using hdeg)
  have hc : n+1 ≤ Fintype.card (Option (Fin m)) := by simpa using Nat.succ_le_succ hhi
  obtain ⟨d,hd⟩ := numerator_partial_data A r F β hF hβ hfac hr hri hrn hrz hc
  have h := evaluated_partial_fractions A r F β d hF hβ hfac hr hd
  have hinst := instant_identified A F d r hF h
  simpa only [hinst] using h

/-- Saturated finite quadrature has n massive released atoms for n+1
clamped atoms; the nonzero instantaneous compliance is indispensable. -/
theorem saturated_atomic_inversion (F : ℝ) (hF : 0 < F) (hr : A.reserve = 0) :
    ∃ r : Fin n → ℝ,
      StrictMono r ∧ (∀ i, r i ∈ Ioo (A.mass i.castSucc) (A.mass i.succ)) ∧
      (∀ i, 0 < inverseWeight A F (r i)) ∧
      (∀ z > 0, released A F z =
        instantaneous A F+(F*z)⁻¹+∑ i, inverseWeight A F (r i)/(z+r i)) := by
  refine ⟨insideRoot A,insideRoot_strictMono A, fun i => (insideRoot_spec A i).1, ?_, ?_⟩
  · intro i
    exact inverseWeight_pos A F _ hF (insideRoot_pos A i) (insideRoot_notPole A i)
  · exact construct_D A (insideRoot A) F hF (insideRoot_strictMono A).injective
      (insideRoot_pos A) (insideRoot_notPole A) (fun i => (insideRoot_spec A i).2)
      (numerator_degree_saturated A hr) le_rfl

/-- A positive kinetic reserve gives n+1 positive massive atoms for n+1
clamped nodes, with the extra final interlaced pole and zero instantaneous
compliance. -/
theorem reserved_atomic_inversion (F : ℝ) (hF : 0 < F) (hr : 0 < A.reserve) :
    ∃ r : Fin (n+1) → ℝ,
      Function.Injective r ∧
      (∀ i : Fin n, r i.castSucc ∈ Ioo (A.mass i.castSucc) (A.mass i.succ)) ∧
      A.mass (Fin.last n) < r (Fin.last n) ∧
      (∀ i, 0 < inverseWeight A F (r i)) ∧
      (∀ z > 0, released A F z = (F*z)⁻¹+∑ i, inverseWeight A F (r i)/(z+r i)) := by
  let r : Fin (n+1) → ℝ := Fin.snoc (insideRoot A) (endRoot A hr)
  have hir : ∀ i : Fin n, r i.castSucc ∈ Ioo (A.mass i.castSucc) (A.mass i.succ) := by
    intro i
    simpa [r] using (insideRoot_spec A i).1
  have hl : A.mass (Fin.last n) < r (Fin.last n) := by
    simpa [r] using (endRoot_spec A hr).1
  have hi : Function.Injective r := by
    apply Fin.snoc_injective_of_injective (insideRoot_strictMono A).injective
    rintro ⟨i,hi⟩
    have h := (insideRoot_spec A i).1.2.trans_le (A.ordered.monotone (Fin.le_last i.succ))
    rw [hi] at h
    exact (not_lt_of_ge h.le) (endRoot_spec A hr).1
  have hP : ∀ i, 0 < r i := by
    intro i
    induction i using Fin.lastCases with
    | last => exact (A.mass_pos _).trans hl
    | cast i => exact (A.mass_pos _).trans (hir i).1
  have hn : ∀ i, notPole A (r i) := by
    intro i
    induction i using Fin.lastCases with
    | last => exact notPole_above A _ hl
    | cast i => exact no_pole_gap A i _ (hir i)
  have hZ : ∀ i, clamped A (r i) = 0 := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa [r] using (endRoot_spec A hr).2
    | cast i => simpa [r] using (insideRoot_spec A i).2
  refine ⟨r,hi,hir,hl,fun i => inverseWeight_pos A F _ hF (hP i) (hn i),?_⟩
  intro z hz
  have hD := construct_D A r F hF hi hP hn hZ (numerator_degree_bound A) (by omega) z hz
  simpa [instantaneous,hr.ne'] using hD

#print axioms inverseWeight_pos
#print axioms instantaneous_nonneg
#print axioms saturated_instantaneous_pos
#print axioms saturated_atomic_inversion
#print axioms reserved_atomic_inversion

section Measure
variable {ι : Type*} [Fintype ι]

/-- Actual Bochner atomic measure with nonnegative ENNReal weights. No
unmeasured state is added to either spectral side. -/
def atomicMeasure (r c : ι → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (c i) • Measure.dirac (r i)

theorem atomicMeasure_finite (r c : ι → ℝ) : IsFiniteMeasure (atomicMeasure r c) := by
  refine ⟨?_⟩
  unfold atomicMeasure
  rw [sum_apply]
  exact ENNReal.sum_lt_top.mpr fun i _ => by
    simp

theorem atomicMeasure_gap (r c : ι → ℝ) (a : ℝ) (ha : ∀ i, a ≤ r i) :
    ∀ᵐ y ∂(atomicMeasure r c), a ≤ y := by
  rw [ae_iff, show {y : ℝ | ¬ a ≤ y} = Iio a by ext; simp]
  unfold atomicMeasure
  rw [sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  simp [Measure.dirac_apply' _ measurableSet_Iio, not_lt.mpr (ha i)]

/-- Real integrals against the constructed measure are exactly the named
weighted finite sum. The atoms need no implicit global boundedness. -/
theorem integral_atomicMeasure (r c : ι → ℝ) (h : ℝ → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∫ y, h y ∂(atomicMeasure r c)) = ∑ i, c i*h (r i) := by
  unfold atomicMeasure
  rw [integral_finsetSum_measure (fun i _ =>
    (integrable_dirac (by finiteness : ‖h (r i)‖ₑ < ∞)).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc i), smul_eq_mul]

end Measure

/-- The finite clamped nodes give a genuine positive shear measure in the
same concrete Dynamics interface as the continuous mixed-pair response. -/
def clampedShear : SAQG.Full.Dynamics.PositiveShearMeasure where
  mu := atomicMeasure A.mass (fun i => A.line i/A.mass i)
  finite := atomicMeasure_finite _ _
  minGap := A.mass 0
  gap_pos := A.mass_pos 0
  gap := atomicMeasure_gap _ _ _ (fun i => A.ordered.monotone (Fin.zero_le i))

/-- The model's input K/z is the actual positive shear Stieltjes response
plus its specified reserve, not an independently postulated released law. -/
theorem clamped_from_shear (z : ℝ) :
    clamped A (-z) = A.reserve + (clampedShear A).response z := by
  change A.reserve + ∑ i, A.line i/(A.mass i-(-z)) =
    A.reserve + ∫ y : ℝ, y/(y+z) ∂(atomicMeasure A.mass (fun i => A.line i/A.mass i))
  rw [integral_atomicMeasure _ _ _ (fun i => div_nonneg (A.line_pos i).le (A.mass_pos i).le)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_neg_eq_add]
  by_cases h : A.mass i+z = 0
  · simp [h]
  · field_simp [(A.mass_pos i).ne', h]

private theorem convert_to_released_measure {ι : Type*} [Fintype ι] (r : ι → ℝ) (F : ℝ)
    (hR : ∀ i, A.mass 0 ≤ r i) (hc : ∀ i, 0 < inverseWeight A F (r i))
    (h : ∀ z > 0, released A F z =
      instantaneous A F+(F*z)⁻¹+∑ i, inverseWeight A F (r i)/(z+r i)) :
    ∃ N : Measure ℝ, IsFiniteMeasure N ∧ (∀ᵐ y ∂N, A.mass 0 ≤ y) ∧
      ∀ z > 0, released A F z = instantaneous A F+(F*z)⁻¹+∫ y, (y+z)⁻¹ ∂N := by
  let N := atomicMeasure r (fun i => inverseWeight A F (r i))
  refine ⟨N,atomicMeasure_finite _ _,atomicMeasure_gap _ _ _ hR,?_⟩
  intro z hz
  rw [h z hz, integral_atomicMeasure _ _ _ (fun i => (hc i).le)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [div_eq_mul_inv,add_comm z]

/-- Constructive existence of the finite released positive measure for the
actual calibrated measured K. Saturation and positive reserve are not
confused, and continuum spectral inversion remains a separate theorem. -/
theorem released_positive_atomic_measure (F : ℝ) (hF : 0 < F) :
    ∃ N : Measure ℝ, IsFiniteMeasure N ∧ (∀ᵐ y ∂N, A.mass 0 ≤ y) ∧
      ∀ z > 0, released A F z = instantaneous A F+(F*z)⁻¹+∫ y, (y+z)⁻¹ ∂N := by
  by_cases hr : A.reserve = 0
  · obtain ⟨r,_,hi,hW,hEq⟩ := saturated_atomic_inversion A F hF hr
    exact convert_to_released_measure A r F
      (fun i => ((A.ordered.monotone (Fin.zero_le i.castSucc)).trans_lt (hi i).1).le) hW hEq
  · have hres : 0 < A.reserve := lt_of_le_of_ne A.reserve_nonneg (Ne.symm hr)
    obtain ⟨r,_,hi,hl,hW,hEq⟩ := reserved_atomic_inversion A F hF hres
    have hR (i : Fin (n+1)) : A.mass 0 ≤ r i := by
      induction i using Fin.lastCases with
      | last => exact (A.ordered.monotone (Fin.zero_le (Fin.last n))).trans hl.le
      | cast i => exact (A.ordered.monotone (Fin.zero_le i.castSucc)).trans (hi i).1.le
    refine convert_to_released_measure A r F hR hW ?_
    intro z hz
    simpa [instantaneous,hr] using hEq z hz

#print axioms atomicMeasure_finite
#print axioms atomicMeasure_gap
#print axioms integral_atomicMeasure
#print axioms clamped_from_shear
#print axioms released_positive_atomic_measure

private theorem normalized_rootProduct {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (h : ∀ i, 0 < r i) (z : ℝ) :
    (rootProduct r).eval (-z) = (rootProduct r).eval 0 * ∏ i, (1+z/r i) := by
  rw [eval_rootProduct, eval_rootProduct, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  field_simp [(h i).ne']
  ring

/-- The literal normalized product from the finite resolution, with the
normalization supplied by the massless calibrated value H(0)=1. -/
theorem clamped_normalized_product {ι : Type*} [Fintype ι] (r : ι → ℝ) (β : ℝ)
    (hr : ∀ i, 0 < r i) (hfac : numerator A = C β*rootProduct r) (z : ℝ) (hz : 0 ≤ z) :
    clamped A (-z) = (∏ i, (1+z/r i))/(∏ i, (1+z/A.mass i)) := by
  have h0 : notPole A 0 := fun i => (A.mass_pos i).ne
  have hx : notPole A (-z) := fun i => by
    exact (lt_of_le_of_lt (neg_nonpos.mpr hz) (A.mass_pos i)).ne
  have hM : (denominator A).eval 0 ≠ 0 := denominator_ne A 0 h0
  have hD : ∏ i, (1+z/A.mass i) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hz (A.mass_pos i).le)).ne'
  have hc : β*(rootProduct r).eval 0 = (denominator A).eval 0 := by
    rw [← eval_C_mul, ← hfac, numerator_factor A 0 h0, clamped_at_zero, one_mul]
  have hN : (numerator A).eval (-z) = (denominator A).eval 0 * ∏ i, (1+z/r i) := by
    rw [hfac,eval_mul,eval_C,normalized_rootProduct r hr z, ← mul_assoc,hc]
  have hP : (denominator A).eval (-z) = (denominator A).eval 0*∏ i, (1+z/A.mass i) :=
    normalized_rootProduct A.mass A.mass_pos z
  rw [eq_div_iff hD]
  apply mul_left_cancel₀ hM
  calc
    _ = clamped A (-z) * (denominator A).eval (-z) := by rw [hP]; ring
    _ = _ := (numerator_factor A (-z) hx).symm.trans hN

/-- In the reserved finite calculation there is one normalized factor per
clamped pole, with the same interlacing roots as the released construction. -/
theorem reserved_normalized_product (hr : 0 < A.reserve) :
    ∃ r : Fin (n+1) → ℝ,
      (∀ i : Fin n, r i.castSucc ∈ Ioo (A.mass i.castSucc) (A.mass i.succ)) ∧
      A.mass (Fin.last n) < r (Fin.last n) ∧
      ∀ z ≥ 0, clamped A (-z) = (∏ i, (1+z/r i))/(∏ i, (1+z/A.mass i)) := by
  let r : Fin (n+1) → ℝ := Fin.snoc (insideRoot A) (endRoot A hr)
  have hir (i : Fin n) : r i.castSucc ∈ Ioo (A.mass i.castSucc) (A.mass i.succ) := by
    simpa [r] using (insideRoot_spec A i).1
  have hl : A.mass (Fin.last n) < r (Fin.last n) := by
    simpa [r] using (endRoot_spec A hr).1
  have hi : Function.Injective r := by
    apply Fin.snoc_injective_of_injective (insideRoot_strictMono A).injective
    rintro ⟨i,hi⟩
    have h := (insideRoot_spec A i).1.2.trans_le (A.ordered.monotone (Fin.le_last i.succ))
    rw [hi] at h
    exact (not_lt_of_ge h.le) (endRoot_spec A hr).1
  have hP (i : Fin (n+1)) : 0 < r i := by
    induction i using Fin.lastCases with
    | last => exact (A.mass_pos _).trans hl
    | cast i => exact (A.mass_pos _).trans (hir i).1
  have hn (i : Fin (n+1)) : notPole A (r i) := by
    induction i using Fin.lastCases with
    | last => exact notPole_above A _ hl
    | cast i => exact no_pole_gap A i _ (hir i)
  have hZ (i : Fin (n+1)) : (numerator A).eval (r i) = 0 := by
    rw [numerator_factor A _ (hn i)]
    have hz : clamped A (r i) = 0 := by
      induction i using Fin.lastCases with
      | last => simpa [r] using (endRoot_spec A hr).2
      | cast i => simpa [r] using (insideRoot_spec A i).2
    rw [hz,zero_mul]
  obtain ⟨β,_,hfac⟩ := factor_from_simple_zeros A r hi hZ (by simpa using numerator_degree_bound A)
  exact ⟨r,hir,hl, clamped_normalized_product A r β hP hfac⟩

#print axioms clamped_normalized_product
#print axioms reserved_normalized_product

end
end SAQG.Release.AtomicInversion
