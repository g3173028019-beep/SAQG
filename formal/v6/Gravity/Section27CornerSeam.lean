import Gravity.Section27Rectangle
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The actual local corner patch of the doubled rectangle: two closed
flat quadrant disks with the two corresponding rays identified, not
two arbitrary abstract pages. Complex squaring, written in real
coordinates, is an explicit disk chart after folding. Its overlap with
either unfolded edge is a genuine smooth local map. -/
noncomputable section
set_option autoImplicit false
open Topology Set
namespace SAQG.Full.Gravity.ProductScreen

def cornerNormSq (z : ℝ×ℝ) : ℝ := z.1^2+z.2^2

abbrev QuarterDisc (R : ℝ) :=
  {z : ℝ×ℝ // 0≤z.1 ∧ 0≤z.2 ∧ cornerNormSq z≤R}

abbrev CornerDisc (R : ℝ) := {z : ℝ×ℝ // cornerNormSq z≤R^2}

def cornerSeam (R : ℝ) : Setoid (Bool×QuarterDisc R) where
  r p q := p.2=q.2 ∧ (p.1=q.1 ∨ p.2.val.1*p.2.val.2=0)
  iseqv := by
    constructor
    · intro p; exact ⟨rfl,Or.inl rfl⟩
    · rintro p q ⟨he,h⟩
      refine ⟨he.symm,?_⟩
      rcases h with h|h
      · exact Or.inl h.symm
      · exact Or.inr (he ▸ h)
    · rintro p q t ⟨he,h⟩ ⟨hf,k⟩
      refine ⟨he.trans hf,?_⟩
      rcases h with h|h
      · rcases k with k|k
        · exact Or.inl (h.trans k)
        · exact Or.inr (he.symm ▸ k)
      · exact Or.inr h

abbrev FoldedCorner (R : ℝ) := Quotient (cornerSeam R)

def unfoldedCornerSquare (z : ℝ×ℝ) : ℝ×ℝ :=
  (z.1^2-z.2^2,2*z.1*z.2)

def rawCornerSquare (s : Bool) (z : ℝ×ℝ) : ℝ×ℝ :=
  (z.1^2-z.2^2,sheetSign s*(2*z.1*z.2))

theorem actual_raw_corner_normSq (s : Bool) (z : ℝ×ℝ) :
    cornerNormSq (rawCornerSquare s z)=(cornerNormSq z)^2 := by
  cases s <;> simp [rawCornerSquare,sheetSign,cornerNormSq] <;> ring

def cornerSquareLift (R : ℝ) (_hR : 0≤R) (p : Bool×QuarterDisc R) : CornerDisc R :=
  ⟨rawCornerSquare p.1 p.2.val,by
    rw [actual_raw_corner_normSq]
    exact pow_le_pow_left₀ (add_nonneg (sq_nonneg _) (sq_nonneg _)) p.2.property.2.2 _⟩

theorem cornerSquare_identifies_exact_axes {R : ℝ} (hR : 0≤R)
    (p q : Bool×QuarterDisc R) :
    cornerSquareLift R hR p=cornerSquareLift R hR q ↔ (cornerSeam R).r p q := by
  rcases p with ⟨s,p⟩; rcases q with ⟨t,q⟩
  constructor
  · intro h
    have e := congrArg Subtype.val h
    change rawCornerSquare s p.val=rawCornerSquare t q.val at e
    have hSum : cornerNormSq p.val=cornerNormSq q.val := by
      apply (sq_eq_sq₀ (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp
      rw [←actual_raw_corner_normSq s,←actual_raw_corner_normSq t,e]
    have hDiff : p.val.1^2-p.val.2^2=q.val.1^2-q.val.2^2 := congrArg Prod.fst e
    change p.val.1^2+p.val.2^2=q.val.1^2+q.val.2^2 at hSum
    have hP : p=q := by
      apply Subtype.ext
      exact Prod.ext ((sq_eq_sq₀ p.property.1 q.property.1).mp (by linarith))
        ((sq_eq_sq₀ p.property.2.1 q.property.2.1).mp (by linarith))
    subst q
    refine ⟨rfl,?_⟩
    have hY : sheetSign s*(2*p.val.1*p.val.2)=sheetSign t*(2*p.val.1*p.val.2) :=
      congrArg Prod.snd e
    change s=t ∨ p.val.1*p.val.2=0
    cases s <;> cases t
    · exact Or.inl rfl
    · apply Or.inr
      norm_num [sheetSign] at hY
      linear_combination -(1/4:ℝ)*hY
    · apply Or.inr
      norm_num [sheetSign] at hY
      linear_combination (1/4:ℝ)*hY
    · exact Or.inl rfl
  · rintro ⟨he,h⟩
    change p=q at he
    subst q
    rcases h with h|h
    · change s=t at h; subst t; rfl
    · change p.val.1*p.val.2=0 at h
      apply Subtype.ext
      change rawCornerSquare s p.val=rawCornerSquare t p.val
      unfold rawCornerSquare
      simp only [mul_assoc, h, mul_zero]

def actualCornerSquare {R : ℝ} (hR : 0≤R) : FoldedCorner R→CornerDisc R :=
  Quotient.lift (cornerSquareLift R hR) (fun p q =>(cornerSquare_identifies_exact_axes hR p q).mpr)

theorem actualCornerSquare_bijective {R : ℝ} (hR : 0≤R) :
    Function.Bijective (actualCornerSquare hR) := by
  constructor
  · intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro p q e
    exact Quotient.sound ((cornerSquare_identifies_exact_axes hR p q).mp e)
  · rintro ⟨⟨X,Y⟩,hXY⟩
    let C := Real.sqrt (X^2+Y^2)
    have hC : 0≤C := Real.sqrt_nonneg _
    have hCS : C^2=X^2+Y^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hXB : |X|≤C := by
      apply (sq_le_sq₀ (abs_nonneg X) hC).mp
      rw [sq_abs,hCS]; nlinarith only [sq_nonneg Y]
    have hxPlus : 0≤(C+X)/2 := by linarith only [(abs_le.mp hXB).1]
    have hyMinus : 0≤(C-X)/2 := by linarith only [(abs_le.mp hXB).2]
    let x := Real.sqrt ((C+X)/2)
    let y := Real.sqrt ((C-X)/2)
    have hx : 0≤x := Real.sqrt_nonneg _
    have hy : 0≤y := Real.sqrt_nonneg _
    have hx₂ : x^2=(C+X)/2 := Real.sq_sqrt hxPlus
    have hy₂ : y^2=(C-X)/2 := Real.sq_sqrt hyMinus
    have hCR : C≤R := (sq_le_sq₀ hC hR).mp (by simpa [hCS,cornerNormSq] using hXY)
    have hzR : cornerNormSq (x,y)≤R := by
      change x^2+y^2≤R; linarith only [hx₂,hy₂,hCR]
    have hYabs : 2*x*y=|Y| := by
      apply (sq_eq_sq₀ (by positivity) (abs_nonneg Y)).mp
      rw [sq_abs, mul_pow,mul_pow,hx₂,hy₂]
      linear_combination hCS
    let p : QuarterDisc R := ⟨(x,y),hx,hy,hzR⟩
    refine ⟨Quotient.mk _ (decide (0≤Y),p),?_⟩
    apply Subtype.ext
    change (x^2-y^2,sheetSign (decide (0≤Y))*(2*x*y))=(X,Y)
    apply Prod.ext
    · change x^2-y^2=X; linarith only [hx₂,hy₂]
    · change sheetSign (decide (0≤Y))*(2*x*y)=Y
      rw [hYabs]
      by_cases hz : 0≤Y
      · simp [sheetSign,hz,abs_of_nonneg hz]
      · simp [sheetSign,hz,abs_of_neg (lt_of_not_ge hz)]

theorem quarterDisc_isCompact (R : ℝ) (hR : 0≤R) :
    IsCompact {z : ℝ×ℝ | 0≤z.1 ∧ 0≤z.2 ∧ cornerNormSq z≤R} := by
  have hK : IsCompact (Icc (0:ℝ) (Real.sqrt R) ×ˢ Icc (0:ℝ) (Real.sqrt R)) :=
    isCompact_Icc.prod isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · have hc : Continuous cornerNormSq :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter (isClosed_le hc continuous_const))
  · intro z hz
    rcases hz with ⟨hx,hy,hz⟩
    have hS : (Real.sqrt R)^2=R := Real.sq_sqrt hR
    change z.1^2+z.2^2≤R at hz
    refine ⟨⟨hx,?_⟩,⟨hy,?_⟩⟩
    · exact (sq_le_sq₀ hx (Real.sqrt_nonneg _)).mp (by nlinarith only [hz,hS,sq_nonneg z.2])
    · exact (sq_le_sq₀ hy (Real.sqrt_nonneg _)).mp (by nlinarith only [hz,hS,sq_nonneg z.1])

theorem actualCornerSquare_continuous {R : ℝ} (hR : 0≤R) :
    Continuous (actualCornerSquare hR) := by
  apply Continuous.quotient_lift
  apply Continuous.subtype_mk
  have hx : Continuous (fun z : Bool×QuarterDisc R=>z.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hy : Continuous (fun z : Bool×QuarterDisc R=>z.2.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have hs : Continuous (fun z : Bool×QuarterDisc R=>sheetSign z.1) :=
    (continuous_of_discreteTopology : Continuous sheetSign).comp continuous_fst
  exact ((hx.pow 2).sub (hy.pow 2)).prodMk (hs.mul ((hx.const_mul 2).mul hy))

def actual_folded_corner_disk_homeomorphism {R : ℝ} (hR : 0≤R) :
    FoldedCorner R ≃ₜ CornerDisc R := by
  letI : CompactSpace (QuarterDisc R) := isCompact_iff_compactSpace.mp (quarterDisc_isCompact R hR)
  let E := Equiv.ofBijective (actualCornerSquare hR) (actualCornerSquare_bijective hR)
  exact Continuous.homeoOfEquivCompactToT2 (f:=E) (actualCornerSquare_continuous hR)

theorem actual_folded_corner_first_edge_chart (s : Bool) (x y : ℝ) :
    rawCornerSquare s (x,y)=unfoldedCornerSquare (x,sheetSign s*y) := by
  cases s <;> simp [rawCornerSquare,unfoldedCornerSquare,sheetSign] <;> ring

theorem actual_folded_corner_second_edge_chart (s : Bool) (x y : ℝ) :
    rawCornerSquare s (x,y)=unfoldedCornerSquare (sheetSign s*x,y) := by
  cases s <;> simp [rawCornerSquare,unfoldedCornerSquare,sheetSign] <;> ring

theorem actual_unfolded_corner_overlap_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) unfoldedCornerSquare := by
  have hx : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Prod.fst : ℝ×ℝ→ℝ) := contDiff_fst
  have hy : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Prod.snd : ℝ×ℝ→ℝ) := contDiff_snd
  exact ((hx.pow 2).sub (hy.pow 2)).prodMk ((contDiff_const.mul hx).mul hy)

#print axioms actual_folded_corner_disk_homeomorphism
#print axioms cornerSquare_identifies_exact_axes
#print axioms actual_folded_corner_first_edge_chart
#print axioms actual_folded_corner_second_edge_chart
#print axioms actual_unfolded_corner_overlap_smooth
end SAQG.Full.Gravity.ProductScreen
