import Release.Section32FixedPVTail
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! For a threshold density that vanishes below the opening, the exact
moving exterior in the translated PV consists of a finite annulus and
a fixed distant upper tail. The annulus uses an ordinary affine
change of variable, with a strictly positive denominator everywhere. -/
namespace SAQG.Release.Section32
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open SAQG.Release.PrincipalValue
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def movingPVAnnulus (f : ℝ→ℝ) (c r s : ℝ) : ℝ :=
  ∫ y in s+r..c+2*r,f y/(y-s)

private def annulusMap (c r s u : ℝ) : ℝ :=
  s+r+(c+2*r-(s+r))*u

theorem actual_moving_pv_annulus_C1
    (f : ℝ→ℝ) (c r : ℝ) (R : 0<r)
    (D : ContDiffOn ℝ 1 f (Ioo c (c+3*r))) :
    ContDiffOn ℝ 1 (movingPVAnnulus f c r) (Ioo (c-r/2) (c+r/2)) := by
  let J := Ioo (c-r/2) (c+r/2)
  let L : ℝ→ℝ := fun s=>c+2*r-(s+r)
  let g : ℝ→ℝ→ℝ := fun s u=>f (annulusMap c r s u)/(annulusMap c r s u-s)
  have Lpos (s : ℝ) (S : s∈J) : 0<L s := by
    unfold L
    linarith [show s<c+r/2 from S.2]
  have zmem (p : ℝ×ℝ) (P : p∈J ×ˢ Icc (0:ℝ) 1) :
      annulusMap c r p.1 p.2∈Ioo c (c+3*r) ∧
      annulusMap c r p.1 p.2-p.1≠0 := by
    have Lp : 0<L p.1 := Lpos p.1 P.1
    have zl : p.1+r≤annulusMap c r p.1 p.2 := by
      exact le_add_of_nonneg_right (mul_nonneg Lp.le P.2.1)
    have zu : annulusMap c r p.1 p.2≤c+2*r := by
      have M := mul_le_of_le_one_right Lp.le P.2.2
      unfold annulusMap
      unfold L at M
      linarith
    exact ⟨⟨by linarith [show c-r/2<p.1 from P.1.1],by linarith⟩,
      (show 0<annulusMap c r p.1 p.2-p.1 by linarith).ne'⟩
  have Z : ContDiff ℝ 1 (fun p : ℝ×ℝ=>annulusMap c r p.1 p.2) := by
    unfold annulusMap
    fun_prop
  have G : ContDiffOn ℝ 1 (Function.uncurry g) (J ×ˢ Icc (0:ℝ) 1) := by
    exact (D.comp Z.contDiffOn (fun p P=>(zmem p P).1)).div
      (Z.sub contDiff_fst).contDiffOn (fun p P=>(zmem p P).2)
  have C := ContDiffOn.parametric_intervalIntegral (μ:=volume) (f:=g) (u:=J)
    (a:=0) (b:=1) (n:=1) (show IsOpen J from isOpen_Ioo)
    (by simpa [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using G)
  have cl : ContDiffOn ℝ 1 L J := by
    apply ContDiff.contDiffOn
    unfold L
    fun_prop
  apply (cl.mul C).congr
  intro s S
  have E := intervalIntegral.smul_integral_comp_add_mul (fun y : ℝ=>f y/(y-s))
    (a:=0) (b:=1) (L s) (s+r)
  change _ = L s*(∫ u in (0:ℝ)..1,g s u)
  change L s*(∫ u in (0:ℝ)..1,g s u)=_ at E
  unfold movingPVAnnulus
  rw [E]
  simp [L]

theorem actual_moving_pv_outer_is_annulus_plus_tail
    (f : ℝ→ℝ) (c r s : ℝ) (R : 0<r)
    (S : s∈Ioo (c-r/2) (c+r/2)) (Z : ∀ y≤c,f y=0)
    (I : Integrable (remainder f s r)) :
    translatedPVOuter f r s=movingPVAnnulus f c r s+fixedPVTail f (c+2*r) s := by
  let G : ℝ→ℝ := fun y=>f y/(y-s)
  let q := c+2*r
  have Str : s+r≤q := by unfold q; linarith [S.2]
  have N : (Ioo (-r) r)ᶜ=Iic (-r)∪Ici r := by
    ext y
    simp only [mem_compl_iff,mem_Ioo,mem_union,mem_Iic,mem_Ici]
    constructor
    · intro H
      rcases le_or_gt y (-r) with Y|Y
      · exact Or.inl Y
      · exact Or.inr (le_of_not_gt (fun T=>H ⟨Y,T⟩))
    · rintro (H|H) T
      · exact (not_lt_of_ge H) T.1
      · exact (not_lt_of_ge H) T.2
  have T : IntegrableOn (fun u=>f (s+u)/u) ((Ioo (-r) r)ᶜ) := by
    have J : Integrable (fun u=> remainder f s r (s+u)) := I.comp_add_left s
    apply J.integrableOn.congr_fun _ (measurableSet_Ioo.compl)
    intro u U
    have P : s+u∉window s r := by
      unfold window
      change ¬ |s+u-s|<r
      rw [add_sub_cancel_left]
      exact fun h=>U (abs_lt.1 h)
    simp [remainder,constantCore,indicator_of_notMem P]
  have H : ∀ u∈Iic (-r),f (s+u)/u=0 := by
    intro u U
    rw [Z (s+u) (by linarith [S.2,show u≤ -r from U]),zero_div]
  have disj : Disjoint (Iic (-r)) (Ici r) :=
    Set.disjoint_left.2 (fun _ L U=>by linarith [show _≤ -r from L,show r≤_ from U])
  have IU : IntegrableOn (fun u=>f (s+u)/u) (Ici r) :=
    T.mono_set (by rw [N]; exact subset_union_right)
  have EQ : (Ici (s+r)).indicator G =
      fun y=> (Ici r).indicator (fun u=>f (s+u)/u) (y-s) := by
    funext y
    by_cases Y : s+r≤y
    · have Y' : y-s∈Ici r := by change r≤y-s; linarith
      rw [indicator_of_mem Y,indicator_of_mem Y']
      unfold G
      rw [show s+(y-s)=y by ring]
    · have Y' : y-s∉Ici r := by change ¬r≤y-s; intro h; exact Y (by linarith)
      rw [indicator_of_notMem Y,indicator_of_notMem Y']
  have HQ : IntegrableOn G (Ici (s+r)) := by
    rw [← integrable_indicator_iff measurableSet_Ici,EQ]
    exact ((integrable_indicator_iff measurableSet_Ici).2 IU).comp_sub_right s
  have UQ : Ici (s+r)=Ico (s+r) q ∪ Ici q := by
    ext y
    constructor
    · intro h
      rcases lt_or_ge y q with Q|Q
      · exact Or.inl ⟨h,Q⟩
      · exact Or.inr Q
    · rintro (h|h)
      · exact h.1
      · exact Str.trans h
  have qdisj : Disjoint (Ico (s+r) q) (Ici q) :=
    Set.disjoint_left.2 (fun _ h h'=>not_lt_of_ge h' h.2)
  unfold translatedPVOuter
  have L : IntegrableOn (fun u=>f (s+u)/u) (Iic (-r)) :=
    T.mono_set (by rw [N]; exact subset_union_left)
  rw [N,setIntegral_union disj measurableSet_Ici L IU,
    setIntegral_congr_fun measurableSet_Iic H,integral_zero,zero_add]
  have J : (∫ u in Ici r,f (s+u)/u)=(∫ y in Ici (s+r),G y) := by
    rw [← integral_indicator measurableSet_Ici,← integral_indicator measurableSet_Ici,EQ,
      integral_sub_right_eq_self]
  have Q1 : IntegrableOn G (Ico (s+r) q) := HQ.mono_set (by rw [UQ]; exact subset_union_left)
  have Q2 : IntegrableOn G (Ici q) := HQ.mono_set (by rw [UQ]; exact subset_union_right)
  rw [J,UQ,setIntegral_union qdisj measurableSet_Ici Q1 Q2]
  unfold movingPVAnnulus fixedPVTail
  rw [intervalIntegral.integral_of_le Str,integral_Ico_eq_integral_Ioc]

#print axioms actual_moving_pv_annulus_C1
#print axioms actual_moving_pv_outer_is_annulus_plus_tail
end
end SAQG.Release.Section32
