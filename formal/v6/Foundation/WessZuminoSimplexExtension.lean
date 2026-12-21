import Foundation.WessZuminoSU3Avoidance
import Foundation.WessZuminoNeighborhoodExtension

/-! Smooth saturation into an arbitrary neighborhood of the true
closed affine 3-simplex in barycentric matrix representatives.
This is stronger than box saturation: it directly extends actual
smooth simplex homotopies while fixing all four actual faces. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

def wzSimplexExpanded (h : ℝ) : Set Real4 :=
  {x | (∀ i, -h ≤ x i) ∧ (∑ i, x i) ∈ Icc (1-h) (1+h)}

theorem wzSimplexWeights_ineq (x : Real4) :
    x ∈ su3Simplex3Weights ↔ (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 := by
  rw [su3Simplex3Weights,Convexity.StdSimplex.range_toFun_comp_weights]
  simp

theorem wzSimplexWeights_compact : IsCompact su3Simplex3Weights := by
  have hc : IsClosed su3Simplex3Weights := by
    rw [su3Simplex3Weights,Convexity.StdSimplex.range_toFun_comp_weights]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
  apply (isCompact_Icc (a := (0:Real4)) (b := 1)).of_isClosed_subset hc
  intro x hx
  obtain ⟨hp,hs⟩ := (wzSimplexWeights_ineq x).mp hx
  refine ⟨hp,fun i => ?_⟩
  simpa [hs] using (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i) : x i ≤ ∑ j, x j)

theorem wzSimplexExpanded_near {h : ℝ} (hh : 0 < h) (x : Real4) (hx : x ∈ wzSimplexExpanded h) :
    x ∈ Metric.cthickening (6*h) su3Simplex3Weights := by
  let m := ∑ i : Fin 4, x i
  let s := m+4*h
  have hml : 1-h ≤ m := hx.2.1
  have hmu : m ≤ 1+h := hx.2.2
  have hs : 0 < s := by dsimp [s]; linarith
  let y : Real4 := fun i => (x i+h)/s
  have hypos (i : Fin 4) : 0 ≤ y i := div_nonneg (by linarith [hx.1 i]) hs.le
  have hys : (∑ i, y i) = 1 := by
    change (∑ i : Fin 4, (x i+h)/s) = 1
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    have hcard : (∑ _i : Fin 4, h) = 4*h := by simp
    rw [hcard]
    exact div_self hs.ne'
  have hy : y ∈ su3Simplex3Weights := (wzSimplexWeights_ineq y).mpr ⟨hypos,hys⟩
  apply Metric.mem_cthickening_of_dist_le x y (6*h) _ hy
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ 6*h by positivity)).2
  intro i
  change ‖x i-y i‖ ≤ 6*h
  rw [Real.norm_eq_abs,abs_le]
  have hYi : y i ≤ 1 := by
    have ht : y i ≤ ∑ j : Fin 4, y j := Finset.single_le_sum
      (fun j _ => hypos j) (Finset.mem_univ i)
    rwa [hys] at ht
  have hSlo : 0 ≤ s-1 := by dsimp [s]; linarith
  have hShi : s-1 ≤ 5*h := by dsimp [s]; linarith
  have hId : y i*s = x i+h := div_mul_cancel₀ _ hs.ne'
  have hmul₀ := mul_nonneg (hypos i) hSlo
  have hmul₁ : y i*(s-1) ≤ 5*h := by
    calc
      _ ≤ 1*(s-1) := mul_le_mul_of_nonneg_right hYi hSlo
      _ ≤ 5*h := by simpa using hShi
  constructor <;> nlinarith

noncomputable def wzSimplexCutoff (h : ℝ) (x : Real4) : ℝ :=
  let m := ∑ i : Fin 4, x i
  (∏ i : Fin 4, Real.smoothTransition ((x i+h)/h)) *
    Real.smoothTransition ((m-1+h)/h) * Real.smoothTransition ((1+h-m)/h)

theorem wzSimplexCutoff_bounds (h : ℝ) (x : Real4) : wzSimplexCutoff h x ∈ Icc (0:ℝ) 1 := by
  have hp : (∏ i : Fin 4, Real.smoothTransition ((x i+h)/h)) ∈ Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg (fun _ _ => Real.smoothTransition.nonneg _),
      Finset.prod_le_one₀ (fun _ _ => Real.smoothTransition.nonneg _)
        (fun _ _ => Real.smoothTransition.le_one _)⟩
  have hb (z : ℝ) : Real.smoothTransition z ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg z,Real.smoothTransition.le_one z⟩
  exact ⟨mul_nonneg (mul_nonneg hp.1 (hb _).1) (hb _).1,
    (mul_le_mul (mul_le_mul hp.2 (hb _).2 (hb _).1 zero_le_one)
      (hb _).2 (hb _).1 (by positivity)).trans_eq (by ring)⟩

theorem wzSimplexCutoff_one (h : ℝ) (hh : 0 < h) (x : Real4) (hx : x ∈ su3Simplex3Weights) :
    wzSimplexCutoff h x = 1 := by
  obtain ⟨hp,hs⟩ := (wzSimplexWeights_ineq x).mp hx
  have he (i : Fin 4) : Real.smoothTransition ((x i+h)/h) = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hh).mpr (by linarith [hp i]))
  simp [wzSimplexCutoff,he,hs,hh.ne',Real.smoothTransition.one]

theorem wzSimplexCutoff_zero_outside (h : ℝ) (hh : 0 < h) (x : Real4)
    (hx : x ∉ wzSimplexExpanded h) : wzSimplexCutoff h x = 0 := by
  by_cases hX : ∀ i, -h ≤ x i
  · have hm : (∑ i, x i) ∉ Icc (1-h) (1+h) := fun h => hx ⟨hX,h⟩
    by_cases hL : 1-h ≤ ∑ i, x i
    · have hU : 1+h ≤ ∑ i, x i := le_of_lt (lt_of_not_ge (fun h => hm ⟨hL,h⟩))
      have he := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (show 1+h-(∑ i, x i) ≤ 0 by linarith) hh.le)
      simp [wzSimplexCutoff,he]
    · have he := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (show (∑ i, x i)-1+h ≤ 0 by linarith [le_of_lt (lt_of_not_ge hL)]) hh.le)
      simp [wzSimplexCutoff,he]
  · push Not at hX
    obtain ⟨i,hi⟩ := hX
    have he := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (show x i+h ≤ 0 by linarith) hh.le)
    have hprod : (∏ i : Fin 4, Real.smoothTransition ((x i+h)/h)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) he
    simp [wzSimplexCutoff,hprod]

theorem wzSimplexCutoff_contDiff (h : ℝ) : ContDiff ℝ 2 (wzSimplexCutoff h) := by
  have hX (i : Fin 4) : ContDiff ℝ 2 (fun x : Real4 => x i) :=
    (ContinuousLinearMap.proj i : Real4 →L[ℝ] ℝ).contDiff
  have hm : ContDiff ℝ 2 (fun x : Real4 => ∑ i, x i) :=
    ContDiff.sum (fun i _ => hX i)
  have hp : ContDiff ℝ 2 (fun x : Real4 => ∏ i : Fin 4, Real.smoothTransition ((x i+h)/h)) :=
    contDiff_prod (fun i _ => Real.smoothTransition.contDiff.comp
      (((hX i).add contDiff_const).div_const h))
  have hl : ContDiff ℝ 2 (fun x : Real4 => Real.smoothTransition (((∑ i, x i)-1+h)/h)) :=
    Real.smoothTransition.contDiff.comp (((hm.sub contDiff_const).add contDiff_const).div_const h)
  have hr : ContDiff ℝ 2 (fun x : Real4 => Real.smoothTransition ((1+h-(∑ i, x i))/h)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub hm).div_const h)
  exact (hp.mul hl).mul hr

theorem wzSimplex_smooth_saturation (O : Set Real4) (ho : IsOpen O)
    (hO : su3Simplex3Weights ⊆ O) :
    ∃ f : Real4 → Real4, ContDiff ℝ 2 f ∧ MapsTo f univ O ∧ EqOn f id su3Simplex3Weights := by
  obtain ⟨d,hd,hD⟩ := wzSimplexWeights_compact.exists_cthickening_subset_open ho hO
  let h := d/6
  have hh : 0 < h := by positivity
  let p : Real4 := Pi.single 0 1
  have hp : p ∈ su3Simplex3Weights := by
    rw [wzSimplexWeights_ineq]
    constructor
    · intro i
      by_cases hi : i = 0
      · subst i; simp [p]
      · simp [p,Pi.single_eq_of_ne hi]
    · simp [p]
  let f : Real4 → Real4 := fun x =>
    wzSimplexCutoff h x • x + (1-wzSimplexCutoff h x) • p
  have hf : ContDiff ℝ 2 f := ((wzSimplexCutoff_contDiff h).smul contDiff_id).add
    ((contDiff_const.sub (wzSimplexCutoff_contDiff h)).smul contDiff_const)
  refine ⟨f,hf,?_,?_⟩
  · intro x _
    by_cases hx : x ∈ wzSimplexExpanded h
    · apply hD
      rw [show d = 6*h by dsimp [h]; ring]
      apply wzSimplexExpanded_near hh
      let b := wzSimplexCutoff h x
      have hb := wzSimplexCutoff_bounds h x
      have hpb := (wzSimplexWeights_ineq p).mp hp
      constructor
      · intro i
        change -h ≤ b*x i+(1-b)*p i
        have hx₀ := mul_nonneg hb.1 (show 0 ≤ x i+h from by linarith [hx.1 i])
        have hp₀ := mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ p i+h from by linarith [hpb.1 i])
        nlinarith
      · have hs : (∑ i : Fin 4, f x i) = b*(∑ i, x i)+(1-b) := by
          change (∑ i : Fin 4, (b*x i+(1-b)*p i)) = _
          rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hpb.2,mul_one]
        rw [hs]
        have h₀ := mul_nonneg hb.1 (show 0 ≤ (∑ i, x i)-(1-h) from sub_nonneg.mpr hx.2.1)
        have h₁ := mul_nonneg hb.1 (show 0 ≤ 1+h-(∑ i, x i) from sub_nonneg.mpr hx.2.2)
        have h₂ := mul_nonneg (sub_nonneg.mpr hb.2) hh.le
        exact ⟨by nlinarith,by nlinarith⟩
    · have he : f x = p := by simp [f,wzSimplexCutoff_zero_outside h hh x hx]
      rw [he]
      exact hO hp
  · intro x hx
    simp [f,wzSimplexCutoff_one h hh x hx]


theorem wzLocalSimplexHomotopy_extend (O : Set Real4) (ho : IsOpen O)
    (hK : su3Simplex3Weights ⊆ O) (F : ℝ × Real4 → Mat3)
    (hf : ContDiffOn ℝ 2 F ((univ : Set ℝ) ×ˢ O))
    (hU : ∀ p ∈ (univ : Set ℝ) ×ˢ O, F p ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    ∃ U : SmoothSU3 (ℝ × Real4), EqOn U.field F ((univ : Set ℝ) ×ˢ su3Simplex3Weights) := by
  obtain ⟨f,hfC,hfO,hfK⟩ := wzSimplex_smooth_saturation O ho hK
  let q : ℝ × Real4 → ℝ × Real4 := fun x => (x.1,f x.2)
  have hq : ContDiff ℝ 2 q := contDiff_fst.prodMk (hfC.comp contDiff_snd)
  have hmaps : MapsTo q univ ((univ : Set ℝ) ×ˢ O) := fun x _ =>
    ⟨mem_univ _,hfO (mem_univ x.2)⟩
  let U : SmoothSU3 (ℝ × Real4) :=
    ⟨F ∘ q,contDiffOn_univ.mp (hf.comp hq.contDiffOn hmaps),
      fun x => hU (q x) (hmaps (mem_univ x))⟩
  refine ⟨U,?_⟩
  intro x hx
  change F (x.1,f x.2) = F x
  rw [hfK hx.2]
  rfl

end SAQG.Foundation.WessZumino
