import Gravity.Section27PillowCover

/-! Exact deck equivalence on the actual welded two-face quotient.
A seam point is not treated as two physical points. -/
namespace SAQG.Full.Gravity.ProductScreen
open Set Complex Function AddCircle
noncomputable section
set_option maxHeartbeats 1300000

private theorem reIn (z : Circle) : (z:ℂ).re∈Icc (-1:ℝ) 1 := by
  have H := Complex.abs_re_le_norm (z:ℂ)
  rw [Circle.norm_coe] at H
  exact abs_le.mp H

private theorem reOfFold (p q : Circle) (H : pillowFold p=pillowFold q) :
    (p:ℂ).re=(q:ℂ).re := by
  have P := reIn p
  have Q := reIn q
  apply (Real.arccos_inj P.1 P.2 Q.1 Q.2).1
  unfold pillowFold at H
  have T : 0<(16:ℝ)/Real.pi := by positivity
  exact mul_left_cancel₀ T.ne' (by linarith)

private theorem foldFibres (p q : Circle) (H : pillowFold p=pillowFold q) :
    q=p ∨ q=p⁻¹ := by
  have R := reOfFold p q H
  have P := Circle.normSq_coe p
  have Q := Circle.normSq_coe q
  rw [Complex.normSq_apply,R] at P
  rw [Complex.normSq_apply] at Q
  have S : (q:ℂ).im^2=(p:ℂ).im^2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp S with E|E
  · left
    exact Subtype.ext (Complex.ext R.symm E)
  · right
    apply Subtype.ext
    rw [Circle.coe_inv_eq_conj]
    exact Complex.ext R.symm E

private theorem invSelf (p : Circle) (Z : (p:ℂ).im=0) : p⁻¹=p := by
  apply Subtype.ext
  rw [Circle.coe_inv_eq_conj]
  exact Complex.ext rfl (by change -(p:ℂ).im=(p:ℂ).im; rw [Z,neg_zero])

private theorem foldBoundary (p : Circle) (H : |pillowFold p|=8) : (p:ℂ).im=0 := by
  have K : 0<(16:ℝ)/Real.pi := by positivity
  have E : 16/Real.pi*Real.pi=16 := div_mul_cancel₀ _ Real.pi_ne_zero
  have R := reIn p
  have C := Real.cos_arccos R.1 R.2
  have P : (p:ℂ).re=1 ∨ (p:ℂ).re= -1 := by
    rcases (abs_eq (by norm_num : 0≤(8:ℝ))).mp H with A|A
    · right
      unfold pillowFold at A
      have T : Real.arccos (p:ℂ).re=Real.pi :=
        mul_left_cancel₀ K.ne' (by linarith)
      rw [T,Real.cos_pi] at C
      exact C.symm
    · left
      unfold pillowFold at A
      have T : Real.arccos (p:ℂ).re=0 := by
        apply mul_left_cancel₀ K.ne'
        linarith
      rw [T,Real.cos_zero] at C
      exact C.symm
  have N := Circle.normSq_coe p
  rw [Complex.normSq_apply] at N
  rcases P with R|R <;> rw [R] at N <;> nlinarith

private theorem seamIndicatorZero (p : Circle×Circle)
    (H : rectRadius 8 8 (pillowBoxPoint p)=1) : pillowSideIndicator p=0 := by
  change max |pillowFold p.1/8| |pillowFold p.2/8|=1 at H
  have F (c : Circle) (C : |pillowFold c/8|=1) : (c:ℂ).im=0 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)] at C
    apply foldBoundary
    linarith
  unfold pillowSideIndicator
  by_cases S : |pillowFold p.1/8|≤|pillowFold p.2/8|
  · rw [max_eq_right S] at H
    rw [F _ H,mul_zero]
  · rw [max_eq_left (le_of_lt (not_le.mp S))] at H
    rw [F _ H,zero_mul]

private def pillowSide (p : Circle×Circle) : Bool :=
  if 0≤pillowSideIndicator p then true else false

private theorem atBox (p : Circle×Circle) :
    pillowFlatCircleCover p=Quotient.mk (rectangleSeam 8 8) (pillowSide p,pillowBoxPoint p) := by
  unfold pillowFlatCircleCover pillowSide
  split_ifs
  · exact concrete_flat_at_box true (pillowBoxPoint p)
  · exact concrete_flat_at_box false (pillowBoxPoint p)

private theorem mixedToOrbit (p q : Circle×Circle)
    (E : pillowFlatCircleCover p=pillowFlatCircleCover q)
    (H : pillowSideIndicator q= -pillowSideIndicator p)
    (A : q.1=p.1 ∧ q.2=p.2⁻¹ ∨ q.1=p.1⁻¹ ∧ q.2=p.2) :
    q=p ∨ q=(p.1⁻¹,p.2⁻¹) := by
  have R := Quotient.exact ((atBox p).symm.trans (E.trans (atBox q)))
  change pillowBoxPoint p=pillowBoxPoint q ∧
    (pillowSide p=pillowSide q ∨ rectRadius 8 8 (pillowBoxPoint p)=1) at R
  have Z : pillowSideIndicator p=0 := by
    rcases R.2 with B|W
    · unfold pillowSide at B
      rw [H] at B
      split_ifs at B with P Q <;> linarith
    · exact seamIndicatorZero p W
  change (p.1:ℂ).im*(p.2:ℂ).im=0 at Z
  rcases A with ⟨A,B⟩|⟨A,B⟩ <;> rcases mul_eq_zero.mp Z with X|Y
  · right
    exact Prod.ext (A.trans (invSelf p.1 X).symm) B
  · left
    exact Prod.ext A (B.trans (invSelf p.2 Y))
  · left
    exact Prod.ext (A.trans (invSelf p.1 X)) B
  · right
    exact Prod.ext A (B.trans (invSelf p.2 Y).symm)

theorem actual_pillow_flat_circle_exact_fibres (p q : Circle×Circle) :
    pillowFlatCircleCover p=pillowFlatCircleCover q ↔ q=p ∨ q=(p.1⁻¹,p.2⁻¹) := by
  constructor
  · intro E
    have R := Quotient.exact ((atBox p).symm.trans (E.trans (atBox q)))
    have B : pillowBoxPoint p=pillowBoxPoint q := R.1
    have X : pillowFold p.1=pillowFold q.1 := congrArg (fun z : Rect 8 8=>z.1.val) B
    have Y : pillowFold p.2=pillowFold q.2 := congrArg (fun z : Rect 8 8=>z.2.val) B
    rcases foldFibres _ _ X with A|A <;> rcases foldFibres _ _ Y with C|C
    · exact Or.inl (Prod.ext A C)
    · apply mixedToOrbit _ _ E _ (Or.inl ⟨A,C⟩)
      simp [pillowSideIndicator,A,C]
    · apply mixedToOrbit _ _ E _ (Or.inr ⟨A,C⟩)
      simp [pillowSideIndicator,A,C]
    · exact Or.inr (Prod.ext A C)
  · rintro (rfl|rfl)
    · rfl
    · exact (pillow_flat_circle_cover_involution p).symm

theorem actual_pillow_flat_torus_exact_fibres (p q : UnitAddTorus (Fin 2)) :
    pillowFlatTorusCover p=pillowFlatTorusCover q ↔ q=p ∨ q= -p := by
  constructor
  · intro H
    unfold pillowFlatTorusCover at H
    have J := (actual_pillow_flat_circle_exact_fibres _ _).1 H
    have I := AddCircle.injective_toCircle (by norm_num : (1:ℝ)≠0)
    rcases J with E|E
    · left
      funext i
      fin_cases i
      · exact I (congrArg Prod.fst E)
      · exact I (congrArg Prod.snd E)
    · right
      funext i
      apply I
      rw [Pi.neg_apply,AddCircle.toCircle_neg]
      fin_cases i
      · exact congrArg Prod.fst E
      · exact congrArg Prod.snd E
  · rintro (rfl|rfl)
    · rfl
    · exact (pillow_flat_torus_cover_involution p).symm

private theorem circleFirstFace (x : Set.Icc (-8:ℝ) 8) :
    ∃ p : Circle, pillowFold p=x.val ∧ 0≤(p:ℂ).im := by
  let u := (x.val+8)/32
  have I : u∈Icc (0:ℝ) (1/2) := ⟨by dsimp [u]; linarith [x.property.1],
    by dsimp [u]; linarith [x.property.2]⟩
  refine ⟨Circle.exp (2*Real.pi*u),?_,?_⟩
  · rw [pillow_fold_on_front_arc _ I]
    unfold u
    ring
  · rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity [I.1])
      (by nlinarith [Real.pi_pos,I.2])

theorem actual_pillow_flat_circle_surjective : Surjective pillowFlatCircleCover := by
  intro y
  refine Quotient.inductionOn y (fun a=>?_)
  obtain ⟨s,b⟩ := a
  obtain ⟨p,P,H⟩ := circleFirstFace b.1
  obtain ⟨q,Q,J⟩ := circleFirstFace b.2
  have A : pillowFlatPair (p,q)=(b.1.val,b.2.val) := Prod.ext P Q
  have I : 0≤pillowSideIndicator (p,q) := mul_nonneg H J
  cases s
  · by_cases Z : pillowSideIndicator (p,q)=0
    · refine ⟨(p,q),?_⟩
      rw [pillowFlatCircleCover,ite_eq_left I,pillow_flat_face_seam _ Z,A,concrete_flat_at_box]
    · have K : pillowFlatPair (p⁻¹,q)=(b.1.val,b.2.val) := Prod.ext
        ((pillow_fold_inversion p).trans P) Q
      have N : pillowSideIndicator (p⁻¹,q)= -pillowSideIndicator (p,q) := by
        simp [pillowSideIndicator]
      refine ⟨(p⁻¹,q),?_⟩
      rw [pillowFlatCircleCover,ite_eq_right (by rw [N]; exact not_le.mpr (neg_neg_of_pos
        (lt_of_le_of_ne I (Ne.symm Z)))),K,concrete_flat_at_box]
  · refine ⟨(p,q),?_⟩
    rw [pillowFlatCircleCover,ite_eq_left I,A,concrete_flat_at_box]

theorem actual_pillow_flat_torus_surjective : Surjective pillowFlatTorusCover := by
  intro y
  obtain ⟨⟨p,q⟩,H⟩ := actual_pillow_flat_circle_surjective y
  let e := AddCircle.homeomorphCircle (by norm_num : (1:ℝ)≠0)
  let x : UnitAddTorus (Fin 2) := ![e.symm p,e.symm q]
  refine ⟨x,?_⟩
  have P : AddCircle.toCircle (x 0)=p := by
    rw [←AddCircle.homeomorphCircle_apply (by norm_num : (1:ℝ)≠0)]
    exact e.apply_symm_apply p
  have Q : AddCircle.toCircle (x 1)=q := by
    rw [←AddCircle.homeomorphCircle_apply (by norm_num : (1:ℝ)≠0)]
    exact e.apply_symm_apply q
  unfold pillowFlatTorusCover
  rw [P,Q]
  exact H

#print axioms actual_pillow_flat_circle_exact_fibres
#print axioms actual_pillow_flat_torus_exact_fibres
#print axioms actual_pillow_flat_circle_surjective
#print axioms actual_pillow_flat_torus_surjective
end
end SAQG.Full.Gravity.ProductScreen

