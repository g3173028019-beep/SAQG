import Std

/-!
Type bridge from the finite first-order massive support (§5.5) to the positive
Stieltjes measure (§6) and shear inertia (§15). All sums range over actual
finite port coordinates, with the weights and their normalization retained.
-/
namespace SAQG.Full.Dynamics
open Std Lean.Grind

variable {K : Type u} [Field K]

def total {α : Type v} (xs : List α) (f : α → K) : K :=
  match xs with
  | [] => 0
  | x::xs => f x + total xs f

theorem total_add {α : Type v} (xs : List α) (f g : α → K) :
    total xs (fun i => f i+g i) = total xs f+total xs g := by
  induction xs with
  | nil => simp [total, Semiring.add_zero]
  | cons x xs ih => simp only [total,ih]; grind

theorem total_mul {α : Type v} (xs : List α) (f : α → K) (c : K) :
    total xs (fun i => f i*c) = total xs f*c := by
  induction xs with
  | nil => simp [total, Semiring.zero_mul]
  | cons x xs ih => simp only [total,ih]; grind

theorem total_congr {α : Type v} (xs : List α) (f g : α → K)
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem total_swap {α : Type v} {β : Type w} (xs : List α) (ys : List β)
    (f : α → β → K) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [total] at *; grind
  | cons x xs ih =>
    simp only [total]
    rw [total_add, ih]

theorem total_prod {α : Type v} {β : Type w} (xs : List α) (ys : List β)
    (f : α → K) (g : β → K) :
    total xs (fun i => total ys (fun j => f i*g j)) = total xs f * total ys g := by
  rw [← total_mul]
  apply total_congr
  intro i _
  calc
    total ys (fun j => f i*g j) = total ys (fun j => g j*f i) := by
      apply total_congr; intro; grind
    _ = f i*total ys g := by rw [total_mul, CommRing.mul_comm]

section Order
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem total_nonneg {α : Type v} (xs : List α) (f : α → K)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ total xs f := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [total]; grind

theorem total_mono {α : Type v} (xs : List α) (f g : α → K)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [total]; grind

theorem total_pos {α : Type v} (xs : List α) (f : α → K)
    (h : ∀ x ∈ xs, 0 ≤ f x) (hp : ∃ x ∈ xs, 0 < f x) : 0 < total xs f := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    obtain ⟨y, hy, hh⟩ := hp
    have hx := h x (by simp)
    have hs : ∀ t ∈ xs, 0 ≤ f t := fun t ht => h t (by simp [ht])
    have hxs := total_nonneg xs f hs
    simp only [List.mem_cons] at hy
    simp only [total]
    rcases hy with rfl | hy
    · grind
    · have := ih hs ⟨y,hy,hh⟩
      grind

structure Level (K : Type u) [Field K] [LT K] [LE K] where
  mass : K
  weight : K
  mass_pos : 0 < mass
  weight_nonneg : 0 ≤ weight

/-- Spectral resolution of the same first-order support, not additional
fields. The `Level.weight` is the squared port projection p_j. -/
structure Support (K : Type u) [Field K] [LT K] [LE K] where
  levels : List (Level K)
  normalized : total levels Level.weight = 1

def alphaPart (lam : K) (j : Level K) : K := j.weight * j.mass / (lam+j.mass^2)
def betaPart (lam : K) (j : Level K) : K := j.weight / (lam+j.mass^2)

def alpha (P : Support K) (lam : K) : K := total P.levels (alphaPart lam)
def beta (P : Support K) (lam : K) : K := total P.levels (betaPart lam)
def portResponse (P : Support K) (lam : K) : K := (alpha P lam)^2 + lam*(beta P lam)^2

def pairWeight (j i : Level K) : K := j.weight*i.weight*j.mass/(j.mass+i.mass)
def pairKernel (lam : K) (j i : Level K) : K :=
  (j.weight*i.weight*(lam+j.mass*i.mass))/((lam+j.mass^2)*(lam+i.mass^2))

def portWeight (P : Support K) (j : Level K) : K :=
  2*total P.levels (fun i => pairWeight j i)

def guideMom (P : Support K) (lam : K) (k : Nat) : K :=
  total P.levels (fun j => portWeight P j * ((lam+j.mass^2)⁻¹)^k)

private theorem pos_mass_denom (j : Level K) (lam : K) (hlam : 0 ≤ lam) :
    0 < lam+j.mass^2 := by
  have := OrderedRing.mul_pos j.mass_pos j.mass_pos
  grind

private theorem split_pair (lam : K) (hlam : 0 ≤ lam) (j i : Level K) :
    pairKernel lam j i =
      pairWeight j i / (lam+j.mass^2) + pairWeight i j / (lam+i.mass^2) := by
  have h1 := Field.inv_mul_cancel (Preorder.ne_of_gt (pos_mass_denom j lam hlam))
  have h2 := Field.inv_mul_cancel (Preorder.ne_of_gt (pos_mass_denom i lam hlam))
  have hm : 0 < j.mass+i.mass := by
    have := j.mass_pos
    have := i.mass_pos
    grind
  have h3 := Field.inv_mul_cancel (Preorder.ne_of_gt hm)
  unfold pairKernel pairWeight
  rw [show i.mass+j.mass=j.mass+i.mass by grind]
  simp only [Field.div_eq_mul_inv, Field.inv_mul]
  grind

omit [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem response_pair (lam : K) (j i : Level K) :
    alphaPart lam j * alphaPart lam i + lam*(betaPart lam j*betaPart lam i) = pairKernel lam j i := by
  unfold alphaPart betaPart pairKernel
  simp only [Field.div_eq_mul_inv, Field.inv_mul]
  grind

private theorem swap_weight (j i : Level K) :
    pairWeight j i+pairWeight i j = j.weight*i.weight := by
  have hm : 0 < j.mass+i.mass := by
    have := j.mass_pos
    have := i.mass_pos
    grind
  have hh := Field.inv_mul_cancel (Preorder.ne_of_gt hm)
  unfold pairWeight
  rw [show i.mass+j.mass=j.mass+i.mass by grind]
  simp only [Field.div_eq_mul_inv]
  grind

theorem portWeight_nonneg (P : Support K) (j : Level K) : 0 ≤ portWeight P j := by
  have h := total_nonneg P.levels (fun i => pairWeight j i) (by
    intro i _
    have hm : 0 < j.mass+i.mass := by
      have := j.mass_pos
      have := i.mass_pos
      grind
    unfold pairWeight
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg j.weight_nonneg i.weight_nonneg)
        (Std.le_of_lt j.mass_pos)) (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hm)))
  unfold portWeight
  grind

theorem portWeight_normalized (P : Support K) : total P.levels (portWeight P) = 1 := by
  have hp := P.normalized
  let B := total P.levels (fun j => total P.levels (fun i => pairWeight j i))
  have hs : total P.levels (fun j => total P.levels (fun i => pairWeight i j)) = B := by
    exact total_swap _ _ (fun i j => pairWeight i j) |>.symm
  have hh : total P.levels (portWeight P) = 2*B := by
    calc
      _ = total P.levels (fun j => total P.levels (fun i => pairWeight j i)*2) := by
        apply total_congr; intro j _; unfold portWeight; grind
      _ = _ := by rw [total_mul]; unfold B; grind
  have hc : total P.levels (fun j => total P.levels (fun i => pairWeight j i+pairWeight i j)) = B+B := by
    calc
      _ = total P.levels (fun j => total P.levels (fun i => pairWeight j i)+
        total P.levels (fun i => pairWeight i j)) := by
          apply total_congr; intro j _; rw [total_add]
      _ = _ := by rw [total_add,hs]
  have he : total P.levels (fun j => total P.levels (fun i => pairWeight j i+pairWeight i j)) = 1 := by
    calc
      _ = total P.levels (fun j => total P.levels (fun i => j.weight*i.weight)) := by
        apply total_congr; intro j _
        apply total_congr; intro i _
        exact swap_weight j i
      _ = _ := by rw [total_prod, hp, Semiring.one_mul]
  grind

/-- This is the exact finite first-order-to-squared-gap bridge of §6, with
weights derived from the first-order port function, not an assumed measure. -/
theorem guide_response (P : Support K) (lam : K) (hlam : 0 ≤ lam) :
    portResponse P lam = guideMom P lam 1 := by
  let xs := P.levels
  let kern := fun (j i : Level K) => pairWeight j i/(lam+j.mass^2)
  let Q := total xs (fun j => total xs (kern j))
  have ha : portResponse P lam = total xs (fun j => total xs (pairKernel lam j)) := by
    unfold portResponse alpha beta
    have hm : ∀ j i, pairKernel lam j i =
        alphaPart lam j * alphaPart lam i + (betaPart lam j*betaPart lam i)*lam := by
      intro j i; rw [← response_pair]; grind
    calc
      _ = (total xs (alphaPart lam) * total xs (alphaPart lam)) +
        (total xs (betaPart lam)*total xs (betaPart lam))*lam := by unfold xs; grind
      _ = total xs (fun j => total xs (fun i => alphaPart lam j*alphaPart lam i)) +
        total xs (fun j => total xs (fun i => betaPart lam j*betaPart lam i))*lam := by rw [total_prod,total_prod]
      _ = total xs (fun j => total xs (fun i =>
          alphaPart lam j*alphaPart lam i+(betaPart lam j*betaPart lam i)*lam)) := by
        rw [← total_mul, ← total_add]
        apply total_congr; intro j _
        rw [← total_mul, ← total_add]
      _ = _ := by
        apply total_congr; intro j _
        apply total_congr; intro i _
        exact (hm j i).symm
  have hb : total xs (fun j => total xs (pairKernel lam j)) = Q+Q := by
    calc
      _ = total xs (fun j => total xs (fun i => kern j i + kern i j)) := by
        apply total_congr; intro j _
        apply total_congr; intro i _
        exact split_pair lam hlam j i
      _ = total xs (fun j => total xs (kern j)+total xs (fun i => kern i j)) := by
        apply total_congr; intro j _
        rw [total_add]
      _ = _ := by rw [total_add,total_swap xs xs (fun j i => kern i j)]
  have hc : Q+Q = guideMom P lam 1 := by
    have hQ : Q = total xs (fun j => total xs (pairWeight j)*(lam+j.mass^2)⁻¹) := by
      unfold Q; apply total_congr; intro j _
      unfold kern; simp only [Field.div_eq_mul_inv, total_mul]
    rw [hQ, ← total_add]
    unfold guideMom
    apply total_congr
    intro j _
    unfold portWeight xs
    grind
  exact ha.trans (hb.trans hc)


/-- Positive symmetric defect integrand of the first-order port relative to
a squared-mass spring. Coincident-mass levels contribute exactly zero. -/
def defectKernel (lam : K) (j i : Level K) : K :=
  j.weight*i.weight*(j.mass-i.mass)^2 / ((lam+j.mass^2)*(lam+i.mass^2))

private theorem denom_identity (lam : K) (hl : 0 ≤ lam) (j i : Level K) :
    defectKernel lam j i + 2*pairKernel lam j i = j.weight * betaPart lam i + i.weight * betaPart lam j := by
  have h1 := Field.inv_mul_cancel (Preorder.ne_of_gt (pos_mass_denom j lam hl))
  have h2 := Field.inv_mul_cancel (Preorder.ne_of_gt (pos_mass_denom i lam hl))
  unfold defectKernel pairKernel betaPart
  simp only [Field.div_eq_mul_inv, Field.inv_mul]
  grind

/-- Finite Cauchy–Schwarz defect for the actual support (fifth §5.5): 
twice the gap between the spring and first-order laws equals a positive
quadratic form measuring the spread in first-order masses. -/
theorem port_defect (P : Support K) (lam : K) (hl : 0 ≤ lam) :
    2*(beta P lam-portResponse P lam) =
    total P.levels (fun j => total P.levels (defectKernel lam j)) := by
  let xs := P.levels
  have h := P.normalized
  have hp : total xs (fun j => total xs (pairKernel lam j)) = portResponse P lam := by
    calc
      _ = total xs (fun j => total xs (fun i =>
        alphaPart lam j*alphaPart lam i+(betaPart lam j*betaPart lam i)*lam)) := by
        apply total_congr; intro j _
        apply total_congr; intro i _
        rw [← response_pair]; grind
      _ = total xs (fun j => total xs (fun i => alphaPart lam j*alphaPart lam i)
        + total xs (fun i => betaPart lam j*betaPart lam i)*lam) := by
        apply total_congr; intro j _
        rw [total_add,total_mul]
      _ = _ := by
        rw [total_add,total_mul,total_prod,total_prod]
        unfold portResponse alpha beta xs
        grind
  have hx :
      total xs (fun j => total xs (fun i => j.weight*betaPart lam i + i.weight*betaPart lam j))
        = 2*beta P lam := by
    calc
      _ = total xs (fun j => total xs (fun i => j.weight*betaPart lam i)) +
          total xs (fun j => total xs (fun i => i.weight*betaPart lam j)) := by
        rw [← total_add]
        apply total_congr; intro j _; rw [total_add]
      _ = _ := by
        rw [total_swap xs xs (fun j i => i.weight*betaPart lam j),total_prod]
        change (total P.levels Level.weight)*(total P.levels (betaPart lam))+
          (total P.levels Level.weight)*(total P.levels (betaPart lam)) = _
        rw [h]
        unfold beta
        grind
  have hy : total xs (fun j => total xs (defectKernel lam j))+
        2*portResponse P lam = 2*beta P lam := by
    rw [← hx,← hp]
    calc
      _ = total xs (fun j => total xs (defectKernel lam j) +
            total xs (pairKernel lam j)*2) := by rw [total_add,total_mul]; grind
      _ = total xs (fun j => total xs (fun i =>
            defectKernel lam j i + 2*pairKernel lam j i)) := by
        apply total_congr; intro j _
        rw [total_add]
        congr 1
        rw [← total_mul]
        apply total_congr; intro i _; grind
      _ = _ := by
        apply total_congr; intro j _
        apply total_congr; intro i _
        exact denom_identity lam hl j i
  change _ = total xs (fun j => total xs (defectKernel lam j))
  grind

private theorem defect_nonneg (lam : K) (hl : 0 ≤ lam) (j i : Level K) :
    0 ≤ defectKernel lam j i := by
  have he := OrderedRing.mul_pos (pos_mass_denom j lam hl) (pos_mass_denom i lam hl)
  have hp := OrderedRing.mul_nonneg j.weight_nonneg i.weight_nonneg
  have hx : 0 ≤ (j.mass-i.mass)^2 := by
    have := OrderedRing.sq_nonneg (a := j.mass-i.mass)
    exact this
  unfold defectKernel
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hp hx)
    (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt he))

theorem first_order_le_spring (P : Support K) (lam : K) (hl : 0 ≤ lam) :
    portResponse P lam ≤ beta P lam := by
  have h := port_defect P lam hl
  have hf := total_nonneg P.levels (fun j => total P.levels (defectKernel lam j))
    (fun j _ => total_nonneg P.levels (defectKernel lam j) (fun i _ => defect_nonneg lam hl j i))
  grind

theorem first_order_lt_spring (P : Support K) (lam : K) (hl : 0 ≤ lam)
    (j i : Level K) (hj : j ∈ P.levels) (hi : i ∈ P.levels)
    (hp : 0 < j.weight) (hq : 0 < i.weight) (hm : j.mass ≠ i.mass) :
    portResponse P lam < beta P lam := by
  have h := port_defect P lam hl
  have he := OrderedRing.mul_pos (pos_mass_denom j lam hl) (pos_mass_denom i lam hl)
  have hs : 0 < (j.mass-i.mass)^2 := by
    have hnn := OrderedRing.sq_nonneg (a := j.mass-i.mass)
    have hn : j.mass-i.mass ≠ 0 := by grind
    have hi2 := Field.inv_mul_cancel hn
    have hz : (j.mass-i.mass)^2 ≠ 0 := by
      intro hc
      have ex : (j.mass-i.mass)^2 * ((j.mass-i.mass)⁻¹)^2 = (1:K) := by grind
      rw [hc, Semiring.zero_mul] at ex
      have := OrderedRing.zero_lt_one (R:=K)
      grind
    exact (Std.lt_iff_le_and_ne).mpr ⟨hnn, Ne.symm hz⟩
  have hb : 0 < defectKernel lam j i := by
    unfold defectKernel; rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hp hq) hs)
      (Field.IsOrdered.inv_pos_iff.mpr he)
  have hv := total_pos P.levels (defectKernel lam j) (fun y _ => defect_nonneg lam hl j y) ⟨i,hi,hb⟩
  have hx := total_pos P.levels (fun x => total P.levels (defectKernel lam x))
    (fun x _ => total_nonneg P.levels (defectKernel lam x) (fun y _ => defect_nonneg lam hl x y)) ⟨j,hj,hv⟩
  grind


/-- Actual loaded compressed resolvent from rev:column / dressed:target.
The inverse equivalence need not be postulated separately. -/
def compressedPort (P : Support K) (c lam : K) : K :=
  portResponse P lam / (1+c*portResponse P lam)

private theorem guide_pos (P : Support K) (lam : K) (hl : 0 ≤ lam) :
    0 < portResponse P lam := by
  have hw : ∃ j ∈ P.levels, 0 < portWeight P j := by
    apply Classical.byContradiction; intro hh
    have hz : total P.levels (portWeight P) = total P.levels (fun _ => (0:K)) := by
      apply total_congr; intro j hj
      have := portWeight_nonneg P j
      have hn : ¬ 0 < portWeight P j := fun q => hh ⟨j,hj,q⟩
      grind
    have he : total P.levels (fun _ => (0:K)) = 0 := by
      induction P.levels with
      | nil => rfl
      | cons j js ih => simp only [total]; grind
    rw [portWeight_normalized,he] at hz
    have := OrderedRing.zero_lt_one (R:=K)
    grind
  rw [guide_response P lam hl]
  obtain ⟨j,hj,hjpos⟩ := hw
  apply total_pos
  · intro i _
    have hi := Field.IsOrdered.inv_pos_iff.mpr (pos_mass_denom i lam hl)
    rw [Semiring.pow_one]
    exact OrderedRing.mul_nonneg (portWeight_nonneg P i) (Std.le_of_lt hi)
  · refine ⟨j,hj,?_⟩
    have hi := Field.IsOrdered.inv_pos_iff.mpr (pos_mass_denom j lam hl)
    rw [Semiring.pow_one]
    exact OrderedRing.mul_pos hjpos hi

theorem compressedPort_inv (P : Support K) (c lam : K) (hc : 0 ≤ c) (hl : 0 ≤ lam) :
    compressedPort P c lam = ( (portResponse P lam)⁻¹+c)⁻¹ := by
  have hi := Field.inv_mul_cancel (Preorder.ne_of_gt (guide_pos P lam hl))
  have hd : 0 < 1+c*portResponse P lam := by
    have := OrderedRing.mul_nonneg hc (Std.le_of_lt (guide_pos P lam hl))
    have := OrderedRing.zero_lt_one (R:=K)
    grind
  have hs : (portResponse P lam)⁻¹+c =
      (portResponse P lam)⁻¹*(1+c*portResponse P lam) := by grind
  rw [hs,Field.inv_mul, Field.inv_inv,compressedPort, Field.div_eq_mul_inv]

private theorem reciprocal_antitone (x y : K) (hx : 0 < x) (hxy : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
  have hy := Std.lt_of_lt_of_le hx hxy
  have ix := Field.inv_mul_cancel (Preorder.ne_of_gt hx)
  have iy := Field.inv_mul_cancel (Preorder.ne_of_gt hy)
  have h := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show 0 ≤ y-x by grind)
      (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hx)))
    (Field.IsOrdered.inv_nonneg_iff.mpr (Std.le_of_lt hy))
  have he : (y-x)*x⁻¹*y⁻¹ = x⁻¹-y⁻¹ := by
    calc
      _ = x⁻¹*(y⁻¹*y)-y⁻¹*(x⁻¹*x) := by grind
      _ = _ := by rw [ix,iy]; grind
  rw [he] at h
  grind

/-- Uniform in the exposure c≥0; delta is a lower bound on all visible
squared masses, not a lower bound on an already integrated kernel. -/
theorem compressedPort_bound (P : Support K) (c lam delta : K)
    (hc : 0 ≤ c) (hl : 0 ≤ lam) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    0 < compressedPort P c lam ∧ compressedPort P c lam ≤ (lam+delta)⁻¹ := by
  have hpos := guide_pos P lam hl
  have hu : portResponse P lam ≤ (lam+delta)⁻¹ := by
    rw [guide_response P lam hl]
    unfold guideMom
    calc
      _ ≤ total P.levels (fun j => portWeight P j*(lam+delta)⁻¹) := by
        apply total_mono; intro j hj
        rw [Semiring.pow_one]
        apply OrderedRing.mul_le_mul_of_nonneg_left _ (portWeight_nonneg P j)
        apply reciprocal_antitone
        · grind
        · have := hg j hj
          grind
      _ = _ := by rw [total_mul,portWeight_normalized,Semiring.one_mul]
  rw [compressedPort_inv P c lam hc hl]
  have hpi := Field.IsOrdered.inv_pos_iff.mpr hpos
  have hpi' : 0 < (portResponse P lam)⁻¹+c := by grind
  have hdown := reciprocal_antitone ((portResponse P lam)⁻¹) ((portResponse P lam)⁻¹+c)
    hpi (by grind)
  rw [Field.inv_inv] at hdown
  exact ⟨Field.IsOrdered.inv_pos_iff.mpr hpi', Std.le_trans hdown hu⟩

/-- Translating one leg of the pair by a displacement with |p|≤1 retains
an integrable *same* dominating kernel C/(k²+δ)² near the zero-energy limit. -/
theorem pair_domination (P : Support K) (c x y p delta : K)
    (hc : 0 ≤ c) (hp : p^2 ≤ 1) (hd : 0 < delta)
    (hg : ∀ j ∈ P.levels, delta ≤ j.mass^2) :
    0 ≤ compressedPort P c (x^2+y^2)*compressedPort P c ((x+p)^2+y^2) ∧
    compressedPort P c (x^2+y^2)*compressedPort P c ((x+p)^2+y^2)
      ≤ (2+2/delta)*((x^2+y^2+delta)⁻¹)^2 := by
  let X := x^2+y^2+delta
  let Y := (x+p)^2+y^2+delta
  let C := 2+2/delta
  have hx2 : 0 ≤ x^2 := OrderedRing.sq_nonneg
  have hy2 : 0 ≤ y^2 := OrderedRing.sq_nonneg
  have hp2 : 0 ≤ (x+p)^2 := OrderedRing.sq_nonneg
  have he2 : 0 ≤ (x+2*p)^2 := OrderedRing.sq_nonneg
  have hx : 0 < X := by unfold X; grind
  have hy : 0 < Y := by unfold Y; grind
  have hdi := Field.IsOrdered.inv_pos_iff.mpr hd
  have hid := Field.inv_mul_cancel (Preorder.ne_of_gt hd)
  have hY0 : 0 ≤ Y-delta := by unfold Y; grind
  have hCY0 : 0 ≤ 2*delta⁻¹*(Y-delta) := by
    exact OrderedRing.mul_nonneg (show 0 ≤ 2*delta⁻¹ by grind) hY0
  have hxy : X ≤ C*Y := by
    have hm : 0 ≤ ((x+2*p)^2 + (1-p^2)*2+y^2+delta) + 2*delta⁻¹*(Y-delta) := by grind
    have iden : C*Y-X =
      ((x+2*p)^2+(1-p^2)*2+y^2+delta)+2*delta⁻¹*(Y-delta) := by
        unfold C; rw [Field.div_eq_mul_inv]
        unfold X Y at *
        grind
    exact OrderedAdd.sub_nonneg_iff.mp (by rw [iden]; exact hm)
  have iiX := Field.inv_mul_cancel (Preorder.ne_of_gt hx)
  have iiY := Field.inv_mul_cancel (Preorder.ne_of_gt hy)
  have ipX := Field.IsOrdered.inv_pos_iff.mpr hx
  have ipY := Field.IsOrdered.inv_pos_iff.mpr hy
  have hBound := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr hxy)
      (Std.le_of_lt ipX)) (Std.le_of_lt ipY)
  have hb : Y⁻¹ ≤ C*X⁻¹ := by
    have iden : (C*Y-X)*X⁻¹*Y⁻¹ = C*X⁻¹-Y⁻¹ := by
      calc
        _ = C*X⁻¹*(Y⁻¹*Y)-Y⁻¹*(X⁻¹*X) := by grind
        _ = _ := by rw [iiX,iiY]; grind
    rw [iden] at hBound
    grind
  obtain ⟨h0,h1⟩ := compressedPort_bound P c (x^2+y^2) delta hc (by grind) hd hg
  obtain ⟨h2,h3⟩ := compressedPort_bound P c ((x+p)^2+y^2) delta hc (by grind) hd hg
  constructor
  · exact OrderedRing.mul_nonneg (Std.le_of_lt h0) (Std.le_of_lt h2)
  · change _ ≤ C*(X⁻¹)^2
    have med1 := OrderedRing.mul_le_mul_of_nonneg_right (show _ ≤ X⁻¹ from h1) (Std.le_of_lt h2)
    have med2 := OrderedRing.mul_le_mul_of_nonneg_left (show _ ≤ Y⁻¹ from h3) (Std.le_of_lt ipX)
    have med3 := OrderedRing.mul_le_mul_of_nonneg_left hb (Std.le_of_lt ipX)
    have comb := Std.le_trans med1 (Std.le_trans med2 med3)
    have iden : X⁻¹*(C*X⁻¹) = C*(X⁻¹)^2 := by grind
    rwa [iden] at comb

end Order
end SAQG.Full.Dynamics
