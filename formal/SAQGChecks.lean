import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Checks on local steps of the shared-area construction

Each statement uses only its displayed hypotheses. This file has no
dependence on an archive, a private library, or an admitted physics claim.
-/

set_option autoImplicit false

namespace SAQGChecks

section Aperture

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (K : Submodule ℂ E) [K.HasOrthogonalProjection]

/-- For an isometric step, the norm deficit is exactly the discarded weight. -/
theorem aperture_deficit (U : E →ₗᵢ[ℂ] E) (x : E) :
    ‖x‖ ^ 2 - ‖K.starProjection (U x)‖ ^ 2 =
      ‖Kᗮ.starProjection (U x)‖ ^ 2 := by
  have he := K.norm_sq_eq_add_norm_sq_projection (U x)
  rw [U.norm_map] at he
  simp only [Submodule.starProjection_apply]
  exact sub_eq_of_eq_add' he

/-- The contribution missing if the first step is read through a smaller cut. -/
theorem intermediate_cut (U V : E →ₗ[ℂ] E) (x : E) :
    K.starProjection (V (U x)) - K.starProjection (V (K.starProjection (U x))) =
      K.starProjection (V (Kᗮ.starProjection (U x))) := by
  apply sub_eq_of_eq_add'
  rw [← map_add, ← map_add, K.starProjection_add_starProjection_orthogonal]

/-- There is no unobserved term for a step which actually preserves the cut. -/
theorem no_lost_term (U V : E →ₗ[ℂ] E) (x : E) (h : U x ∈ K) :
    K.starProjection (V (U x)) = K.starProjection (V (K.starProjection (U x))) := by
  rw [K.starProjection_eq_self_iff.mpr h]

end Aperture

section Work

/-- Excess proper work at a trial inverse lapse after calibration of the load. -/
theorem work_remainder (v load y Y : ℝ) (hY : 0 < Y)
    (balance : load = v * (y ^ 2 - 1)) :
    v * (Y + Y⁻¹ - 2) + load / Y - 2 * v * (y - 1) =
       v * (Y - y) ^ 2 / Y := by
  rw [balance]
  field_simp
  ring

/-- Unique equality case on the positive comparison domain. -/
theorem unique_minimum (v load y Y : ℝ) (hv : 0 < v) (hy : 0 < y) (hY : 0 < Y)
    (balance : load = v * (y ^ 2 - 1)) :
    v * (Y + Y⁻¹ - 2) + load / Y = v * (y + y⁻¹ - 2) + load / y ↔ Y = y := by
  have h0 := work_remainder v load y y hy balance
  rw [sub_self] at h0
  have h : v * (y + y⁻¹ - 2) + load / y = 2 * v * (y - 1) := by
    apply sub_eq_zero.mp
    simpa using h0
  rw [h, ← sub_eq_zero, work_remainder v load y Y hY balance]
  simp [hv.ne', hY.ne', sub_eq_zero]

/-- The finite gap is governed by the arithmetic mean of two inverse lapses. -/
theorem adjacent_gap (v Ω n y z : ℝ) (hy : 0 < y) (hz : 0 < z)
    (high : n * Ω = v * (y ^ 2 - 1))
    (low : (n - 1) * Ω = v * (z ^ 2 - 1)) :
    2 * v * (y - 1) - 2 * v * (z - 1) = 2 * Ω / (y + z) := by
  apply (eq_div_iff (add_pos hy hz).ne').mpr
  linarith only [high, low]

/-- A static check on the two integrated stress contributions of the hollow body. -/
theorem komar_split (a b G Ω : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hG : 0 < G) (hΩ : 0 < Ω)
    (N : ℝ) (hN : N = ((a + 2*b)^2 - 9*b^2) / (18*G*Ω*b)) :
    let y := (a + 2*b) / (3*b)
    let v := b / (2*G)
    Ω*N/y = ((a + 2*b)^2 - 9*b^2) / (6*G*(a + 2*b)) ∧
    v * (y + y⁻¹ - 2) = (a - b)^2 / (6*G*(a + 2*b)) ∧
    Ω*N/y + v * (y + y⁻¹ - 2) = (a - b) / (3*G) := by
  dsimp
  rw [hN]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

end Work

section Clock

/-- A consequence of the two-by-two inequality in the three-scale comparison.
Here H denotes the positive square root of the mean ratio.
The test vector (1,-1/(1+H)) cancels the entire t contribution. -/
theorem clock_speed (H l e t : ℝ) (hH : 0 < H)
    (matrix : ∀ u v : ℝ, t / H^2 * (u + v)^2 ≤
        l * u^2 + 2*e*u*v + t * v^2) :
    2 / (1 + H) * e ≤ l := by
  have h := matrix 1 (-(1/(1+H)))
  have key : t / H^2 * (1 + -(1/(1+H)))^2 = t * (-(1/(1+H)))^2 := by
    field_simp
    ring
  rw [key] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- Strict sufficient threshold. No loss of unitarity is asserted beyond it. -/
theorem clock_quarter (H l e t : ℝ) (hH : 0 < H) (he : 0 < e)
    (ratio : H^2 < 49)
    (matrix : ∀ u v : ℝ, t / H^2 * (u + v)^2 ≤
        l * u^2 + 2*e*u*v + t * v^2) :
    e / 4 < l := by
  have h7 : H < 7 := by nlinarith
  have hb : (1 : ℝ)/4 < 2/(1+H) := by
    apply (lt_div_iff₀ (by positivity : 0 < 1 + H)).mpr
    linarith only [h7]
  have h := mul_lt_mul_of_pos_right hb he
  exact lt_of_eq_of_lt (by ring : e / 4 = 1 / 4 * e) <|
    lt_of_lt_of_le h (clock_speed H l e t hH matrix)

/-- A null direction saturates the speed bound for the abstract matrix test. -/
theorem clock_saturation (H t : ℝ) (hH : 1 ≤ H) (ht : 0 ≤ t) (u v : ℝ) :
    t / H^2 * (u + v)^2 ≤
      (2 / (1+H) * (t/H)) * u^2 + 2*(t/H)*u*v + t*v^2 := by
  have hp : 0 < H := by linarith
  apply sub_nonneg.mp
  have key :
      (2 / (1+H) * (t/H)) * u^2 + 2*(t/H)*u*v + t*v^2 -
      t / H^2 * (u + v)^2 =
      t * (H-1) * (u + (H+1)*v)^2 / (H^2 * (1+H)) := by
    field_simp
    ring
  rw [key]
  exact div_nonneg (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hH)) (sq_nonneg _))
       (by positivity)

end Clock

section Lines

variable {ι : Type*} [Fintype ι]

/-- Resolved detailed balance with a positive splitting factor b.
The ratio b i / b j can be exp(-x * (η i - η j)). -/
theorem resolved_balance (P : ι → ι → ℝ) (p b : ι → ℝ) (z : ℝ)
    (hb : ∀ i, 0 < b i) (hp : ∑ i, p i = 1)
    (row : ∀ i, ∑ j, P i j = p i)
    (pair : ∀ i j, P i j = z * b i * (p j / b j)) :
    (Fintype.card ι : ℝ) * z = 1 ∧
    (∀ i, p i * (∑ j, b j) = b i) ∧
    (∀ i j, P i j = z * p i) := by
  let q := z * ∑ j, p j / b j
  have eq : ∀ i, p i = q * b i := by
    intro i
    rw [← row, show (∑ j, P i j) = ∑ j, z * b i * (p j / b j)
      from Finset.sum_congr rfl (fun j _ => pair i j), ← Finset.mul_sum]
    dsimp [q]
    ring
  have one : q * (∑ j, b j) = 1 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl (fun j _ => (eq j).symm)).trans hp
  have qnz : q ≠ 0 := by
    intro h
    rw [h, zero_mul] at one
    exact zero_ne_one one
  have factor : (Fintype.card ι : ℝ) * z = 1 := by
    apply mul_right_cancel₀ qnz
    have hk : ∀ j, p j / b j = q := by
      intro j
      rw [eq, mul_div_cancel_right₀ _ (hb j).ne']
    calc
      (Fintype.card ι : ℝ) * z * q = z * ((Fintype.card ι : ℝ) * q) := by ring
      _ = z * ∑ _j : ι, q := by simp
      _ = z * ∑ j, p j / b j := by simp only [hk]
      _ = 1 * q := by rw [one_mul]
  refine ⟨factor, ?_, ?_⟩
  · intro i
    rw [eq, mul_comm q (b i), mul_assoc, one, mul_one]
  · intro i j
    rw [pair, eq i, eq j, mul_div_cancel_right₀ _ (hb j).ne']
    ring

/-- If the positive table has one strictly visible mismatch, the averaged
logarithm of its row mean exceeds the stationary mean of the logarithms. -/
theorem stationary_log_gap (T : ι → ι → ℝ) (π h m : ι → ℝ)
    (nonneg : ∀ i j, 0 ≤ T i j) (weight : ∀ i, 0 < π i)
    (row : ∀ i, ∑ j, T i j = 1)
    (stationary : ∀ j, ∑ i, π i * T i j = π j)
    (pos : ∀ j, 0 < h j) (mp : ∀ i, 0 < m i)
    (mean : ∀ i, ∑ j, T i j * h j = m i)
    (mismatch : ∃ i j, 0 < T i j ∧ h j ≠ m i) :
    (∑ i, π i * Real.log (h i)) < ∑ i, π i * Real.log (m i) := by
  have cap (i : ι) : (∑ j, T i j * (Real.log (m i) + h j / m i - 1))
        = Real.log (m i) := by
    simp only [mul_sub, mul_add, ← mul_div_assoc, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, row, mean,
      div_self (mp i).ne']
    ring
  have tangent (i j : ι) :
      Real.log (h j) ≤ Real.log (m i) + h j / m i - 1 := by
    have hi := Real.log_le_sub_one_of_pos (div_pos (pos j) (mp i))
    rw [Real.log_div (pos j).ne' (mp i).ne'] at hi
    linarith only [hi]
  calc
    (∑ j, π j * Real.log (h j)) =
      ∑ j, ∑ i, (π i * T i j) * Real.log (h j) := by
        simp only [← Finset.sum_mul, stationary]
    _ = ∑ i, π i * (∑ j, T i j * Real.log (h j)) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, mul_assoc]
    _ < ∑ i, π i * Real.log (m i) := by
        apply Finset.sum_lt_sum
        · intro i _
          apply mul_le_mul_of_nonneg_left _ (weight i).le
          exact (Finset.sum_le_sum (fun j _ =>
            mul_le_mul_of_nonneg_left (tangent i j) (nonneg i j))).trans_eq (cap i)
        · obtain ⟨i,j,tij,diff⟩ := mismatch
          refine ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left ?_ (weight i)⟩
          apply lt_of_lt_of_eq _ (cap i)
          apply Finset.sum_lt_sum
          · exact fun j' _ => mul_le_mul_of_nonneg_left (tangent i j') (nonneg i j')
          · refine ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left ?_ tij⟩
            have nz : h j / m i ≠ 1 := fun he => diff ((div_eq_one_iff_eq (mp i).ne').mp he)
            have hs := Real.log_lt_sub_one_of_pos (div_pos (pos j) (mp i)) nz
            rw [Real.log_div (pos j).ne' (mp i).ne'] at hs
            linarith only [hs]

/-- A frequency-only line law cannot use x = log d when the dimensionless
frequencies have stationary mean one but are split, and one row mixes
all the positive spectral weights. T need not model a dynamical Markov chain. -/
theorem frequency_only_obstruction (T : ι → ι → ℝ) (π h r : ι → ℝ) (d x : ℝ)
    (hd : 0 < d) (hx : 0 < x)
    (nonneg : ∀ i j, 0 ≤ T i j) (weight : ∀ i, 0 < π i)
    (row : ∀ i, ∑ j, T i j = 1)
    (stationary : ∀ j, ∑ i, π i * T i j = π j)
    (norm : ∑ i, π i = 1) (centered : ∑ i, π i * r i = 1)
    (visible : ∃ k, ∀ j, 0 < T k j) (split : ∃ i j, r i ≠ r j)
    (pos : ∀ i, 0 < h i)
    (balance : ∀ i, h i = d * Real.exp (-(x * r i)) * (∑ j, T i j * h j)) :
    Real.log d < x := by
  let m (i : ι) := ∑ j, T i j * h j
  have mp (i : ι) : 0 < m i := by
    have hi := pos i
    rw [balance i] at hi
    exact pos_of_mul_pos_right hi (mul_pos hd (Real.exp_pos _)).le
  have logm (i : ι) : Real.log (m i) = Real.log (h i) + x * r i - Real.log d := by
    have he := congrArg Real.log (balance i)
    change Real.log (h i) = Real.log (d * Real.exp (-(x * r i)) * m i) at he
    rw [Real.log_mul (mul_pos hd (Real.exp_pos _)).ne' (mp i).ne',
        Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp] at he
    linarith only [he]
  have mismatch : ∃ i j, 0 < T i j ∧ h j ≠ m i := by
    obtain ⟨k, hk⟩ := visible
    by_contra hn
    have hc (j : ι) : h j = m k := by
      by_contra bad
      exact hn ⟨k,j,hk j,bad⟩
    have mc (i : ι) : m i = m k := by
      change (∑ j, T i j * h j) = m k
      simp only [hc, ← Finset.sum_mul, row, one_mul]
    obtain ⟨i,j,hij⟩ := split
    have hi := logm i
    have hj := logm j
    rw [mc i, hc i] at hi
    rw [mc j, hc j] at hj
    exact hij (mul_left_cancel₀ hx.ne' (by linarith only [hi,hj] : x * r i = x * r j))
  have hgap := stationary_log_gap T π h m nonneg weight row stationary pos mp
    (fun _ => rfl) mismatch
  have id : (∑ i, π i * Real.log (m i)) =
      (∑ i, π i * Real.log (h i)) + x - Real.log d := by
    simp only [logm, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, norm, one_mul]
    have hw : (∑ i, π i * (x * r i)) = x := by
      calc
        _ = ∑ i, x * (π i * r i) := Finset.sum_congr rfl (fun i _ => by ring)
        _ = x := by rw [← Finset.mul_sum, centered, mul_one]
    rw [hw]
  rw [id] at hgap
  linarith only [hgap]

end Lines

section Digits

/-- Nine exposed letters. The previous letter enters with the opposite sign. -/
noncomputable def frequency (a b : Fin 9) : ℝ := 1 + ((a.val : ℝ) - b.val) / 64

private abbrev Samples := Fin 9 × Fin 9 × Fin 9

private def shift : Samples ≃ Samples :=
  ⟨fun t => (t.2.1,t.2.2,t.1), fun t => (t.2.2,t.1,t.2.1), fun _ => rfl, fun _ => rfl⟩

private def flip : Samples ≃ Samples :=
  ⟨fun t => (t.2.1,t.1,t.2.2), fun t => (t.2.1,t.1,t.2.2), fun _ => rfl, fun _ => rfl⟩

/-- Explicit nine-letter specialization. Equality against every test b
means equality of the summed weights at each unresolved line. The uniform
triple is a counting device for the frequency-only dwell formula. -/
theorem nine_letter_obstruction (h : ℝ → ℝ) (x : ℝ) (hx : 0 < x)
    (pos : ∀ i j, 0 < h (frequency i j))
    (balance : ∀ b : ℝ → ℝ,
        (∑ t : Fin 9 × Fin 9 × Fin 9,
           b (frequency t.1 t.2.1) * h (frequency t.2.1 t.2.2)) =
        ∑ t : Fin 9 × Fin 9 × Fin 9,
           b (frequency t.1 t.2.1) *
             (h (frequency t.1 t.2.1) * Real.exp (x * frequency t.1 t.2.1) / 9)) :
    Real.log 9 < x := by
  let r (t : Samples) := frequency t.1 t.2.1
  let M (z : ℝ) := h z * Real.exp (x*z) / 9
  have mp (i j : Fin 9) : 0 < M (frequency i j) :=
    div_pos (mul_pos (pos i j) (Real.exp_pos _)) (by norm_num)
  have positive (t : Samples) : 0 < M (r t) := mp _ _
  let q (t : Samples) := h (r (shift t)) / M (r t)
  have qp (t : Samples) : 0 < q t := div_pos (pos _ _) (positive t)
  have identity (t : Samples) :
      Real.log (q t) =
        Real.log (h (r (shift t))) - Real.log (h (r t)) +
         Real.log 9 - x * r t := by
    rw [show q t = h (r (shift t)) / M (r t) from rfl,
        Real.log_div (pos _ _).ne' (positive t).ne']
    dsimp only [M]
    rw [Real.log_div (mul_pos (pos _ _) (Real.exp_pos _)).ne' (by norm_num),
        Real.log_mul (pos _ _).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have mismatch : ∃ t : Samples, q t ≠ 1 := by
    by_contra hn
    have e (t : Samples) : q t = 1 := by
      by_contra bad
      exact hn ⟨t,bad⟩
    have h01 : h (frequency 0 1) = M (frequency 0 0) :=
      (div_eq_one_iff_eq (mp 0 0).ne').mp (e (0,0,1))
    have h00 : h (frequency 0 0) = M (frequency 0 0) :=
      (div_eq_one_iff_eq (mp 0 0).ne').mp (e (0,0,0))
    have i0 := identity (0,0,0)
    have i1 := identity (0,1,1)
    rw [e, Real.log_one] at i0 i1
    change 0 = Real.log (h (frequency 0 0)) - Real.log (h (frequency 0 0)) +
        Real.log 9 - x * frequency 0 0 at i0
    change 0 = Real.log (h (frequency 1 1)) - Real.log (h (frequency 0 1)) +
        Real.log 9 - x * frequency 0 1 at i1
    rw [h01.trans h00.symm] at i1
    norm_num [frequency] at i0 i1
    linarith only [hx,i0,i1]
  have sumq : (∑ t : Samples, q t) = ∑ _t : Samples, (1 : ℝ) := by
    have hb := balance (fun z => (M z)⁻¹)
    calc
      _ = ∑ t : Samples, (M (r t))⁻¹ * h (r (shift t)) :=
        Finset.sum_congr rfl (fun t _ => by dsimp only [q]; rw [div_eq_mul_inv,mul_comm])
      _ = ∑ t : Samples, (M (r t))⁻¹ * M (r t) := hb
      _ = _ := Finset.sum_congr rfl (fun t _ => inv_mul_cancel₀ (positive t).ne')
  have strict : (∑ t : Samples, Real.log (q t)) < 0 := by
    calc
      _ < ∑ t : Samples, (q t - 1) := by
        apply Finset.sum_lt_sum (fun t _ => Real.log_le_sub_one_of_pos (qp t))
        obtain ⟨t, ht⟩ := mismatch
        exact ⟨t, Finset.mem_univ t, Real.log_lt_sub_one_of_pos (qp t) ht⟩
      _ = 0 := by rw [Finset.sum_sub_distrib, sumq, sub_self]
  have centered : (∑ t : Samples, r t) = (∑ _t : Samples, (1 : ℝ)) := by
    have hr : (∑ t : Samples, r (flip t)) = ∑ t : Samples, r t := Equiv.sum_comp flip r
    have htwo : (∑ t : Samples, (r t + r (flip t))) =
        ∑ _t : Samples, ((1:ℝ) + 1) := by
      apply Finset.sum_congr rfl
      intro t _
      change frequency t.1 t.2.1 + frequency t.2.1 t.1 = 1 + 1
      unfold frequency
      ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hr] at htwo
    linarith only [htwo]
  have hshift : (∑ t : Samples, Real.log (h (r (shift t)))) =
        ∑ t : Samples, Real.log (h (r t)) :=
    Equiv.sum_comp shift (fun t => Real.log (h (r t)))
  simp only [identity, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hshift, sub_self, zero_add, centered] at strict
  have hh : (∑ _t : Samples, Real.log 9) =
      Real.log 9 * ∑ _t : Samples, (1 : ℝ) := by
    rw [Finset.mul_sum]
    simp only [mul_one]
  rw [hh] at strict
  apply lt_of_mul_lt_mul_right (sub_neg.mp strict)
  exact Finset.sum_nonneg (fun _ _ => zero_le_one)

end Digits

section Propagation

/-- A nonnegative concave sequence on the half-line cannot start by decreasing. -/
theorem nonnegative_initial_slope (u : ℕ → ℝ) (pos : ∀ n, 0 ≤ u n)
    (concave : ∀ n, u n + u (n+2) ≤ 2 * u (n+1)) :
    u 0 ≤ u 1 := by
  have upper (n : ℕ) :
      u n ≤ u 0 + n * (u 1 - u 0) ∧
      u (n+1) - u n ≤ u 1 - u 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.cast_succ]
        constructor
        · linarith only [ih.1, ih.2]
        · linarith only [concave n, ih.2]
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (u 0 / (u 0 - u 1))
  have hm := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  linarith only [pos n, (upper n).1, hm]

/-- In the locality comparison, this is the last sequence argument for
the quadratic form on repeated positive and negative phase rotations. -/
theorem constant_orbit_step (u : ℤ → ℝ) (pos : ∀ n, 0 ≤ u n)
    (concave : ∀ n, u (n-1) + u (n+1) ≤ 2 * u n) (k : ℤ) :
    u k = u (k+1) := by
  have hf := nonnegative_initial_slope (fun j => u (k + j)) (fun _ => pos _) (by
    intro j
    have h := concave (k+j+1)
    push_cast
    convert h using 2 <;> ring_nf)
  have hb := nonnegative_initial_slope (fun j => u (k + 1 - j)) (fun _ => pos _) (by
    intro j
    have h := concave (k-j)
    push_cast
    rw [add_comm (u _)]
    convert h using 2 <;> ring_nf)
  simp at hf hb
  exact le_antisymm hf hb

end Propagation

#print axioms aperture_deficit
#print axioms intermediate_cut
#print axioms no_lost_term
#print axioms work_remainder
#print axioms unique_minimum
#print axioms adjacent_gap
#print axioms komar_split
#print axioms clock_speed
#print axioms clock_quarter
#print axioms clock_saturation
#print axioms resolved_balance
#print axioms stationary_log_gap
#print axioms frequency_only_obstruction
#print axioms nine_letter_obstruction
#print axioms nonnegative_initial_slope
#print axioms constant_orbit_step

end SAQGChecks
