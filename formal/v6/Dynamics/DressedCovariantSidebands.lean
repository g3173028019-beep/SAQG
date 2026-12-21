import Mathlib.Tactic

/-! The fixed-generator experiment of §18. The same exact squared
matrix elements are used for the frozen and moving assembly. -/
noncomputable section
namespace SAQG.Full.Dynamics.DressedCovariance
variable {ι : Type*} [Fintype ι]

def quotient (E w : ι→ℝ) (z : ℝ) : ℝ :=
  2*∑ i, w i*(E i/(E i^2+z))

def thresholdTerm (d e w : ι→ℝ) (z : ℝ) (i : ι) : ℝ :=
  w i*(e i*(z-d i*(d i+e i)))/(((d i+e i)^2+z)*(d i^2+z))

theorem original_covariant_discrepancy (d e w : ι→ℝ) (z : ℝ)
    (hd : ∀ i, 0<d i) (he : ∀ i, 0≤e i) (hz : 0≤z) :
    quotient (fun i => d i+e i) w z-quotient d w z =
       2*∑ i, thresholdTerm d e w z i := by
  unfold quotient
  rw [← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold thresholdTerm
  have A : 0<(d i+e i)^2+z := add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (add_pos_of_pos_of_nonneg (hd i) (he i))) hz
  have B : 0<d i^2+z := add_pos_of_pos_of_nonneg (sq_pos_of_pos (hd i)) hz
  field_simp [A.ne',B.ne']
  ring

theorem exact_covariant_static_inertia_loss (d e w : ι→ℝ)
    (hd : ∀ i, 0<d i) (he : ∀ i, 0≤e i) :
    quotient d w 0-quotient (fun i => d i+e i) w 0 =
      2*∑ i, w i*e i/(d i*(d i+e i)) := by
  unfold quotient
  rw [← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hd₀ := (hd i).ne'
  have he₀ := (add_pos_of_pos_of_nonneg (hd i) (he i)).ne'
  simp only [add_zero]
  field_simp [hd₀,he₀]
  ring

theorem active_sideband_exact_crossing (d e w : ι→ℝ) (z : ℝ) (i : ι) (hz : 0≤z)
    (hd : 0<d i) (he : 0<e i) (hw : 0<w i) :
    (thresholdTerm d e w z i=0 ↔ z=d i*(d i+e i)) ∧
    (thresholdTerm d e w z i<0 ↔ z<d i*(d i+e i)) ∧
    (0<thresholdTerm d e w z i ↔ d i*(d i+e i)<z) := by
  unfold thresholdTerm
  have A := add_pos_of_pos_of_nonneg (sq_pos_of_pos (add_pos hd he)) hz
  have B := add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) hz
  have hp := mul_pos A B
  have hw' : 0<w i*e i := mul_pos hw he
  rw [← mul_assoc]
  refine ⟨?_,?_,?_⟩
  · rw [div_eq_zero_iff,mul_eq_zero]
    simp [hw'.ne',hp.ne',sub_eq_zero]
  · have hmul : w i*e i*(z-d i*(d i+e i))<0 ↔ z<d i*(d i+e i) := by
      rw [← neg_pos,← mul_neg,mul_pos_iff_of_pos_left hw',neg_pos,sub_neg]
    rw [div_neg_iff,hmul]
    simp [hp, hp.not_gt]
  · rw [div_pos_iff_of_pos_right hp,mul_pos_iff_of_pos_left hw',sub_pos]

theorem finite_active_assembly_two_sides (d e w : ι→ℝ)
    (hd : ∀ i, 0<d i) (he : ∀ i, 0≤e i) (hw : ∀ i, 0≤w i)
    (ha : ∃ i, 0<e i ∧ 0<w i) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧
     (∀ z, 0<z → z<a → quotient (fun i => d i+e i) w z < quotient d w z) ∧
     (∀ z, b<z → quotient d w z < quotient (fun i => d i+e i) w z) := by
  classical
  obtain ⟨i,hi,hi'⟩ := ha
  let M : Finset ℝ := Finset.univ.image (fun i : ι => d i*(d i+e i))
  have hM : M.Nonempty := ⟨d i*(d i+e i),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hm (j : ι) : d j*(d j+e j)∈M := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hpos (x : ℝ) (hx : x∈M) : 0<x := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact mul_pos (hd j) (add_pos_of_pos_of_nonneg (hd j) (he j))
  let a := M.min' hM
  let b := M.max' hM
  have ha₀ : 0<a := hpos a (Finset.min'_mem _ _)
  have hb₀ : 0<b := hpos b (Finset.max'_mem _ _)
  refine ⟨a,b,ha₀,hb₀,?_,?_⟩
  · intro z hz hz'
    apply sub_neg.mp
    rw [original_covariant_discrepancy d e w z hd he hz.le]
    apply mul_neg_of_pos_of_neg (by norm_num)
    refine Finset.sum_neg' (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
    · by_cases h1 : e j=0
      · simp [thresholdTerm,h1]
      by_cases h2 : w j=0
      · simp [thresholdTerm,h2]
      exact ((active_sideband_exact_crossing d e w z j hz.le (hd j)
        (lt_of_le_of_ne (he j) (Ne.symm h1)) (lt_of_le_of_ne (hw j) (Ne.symm h2))).2.1.mpr
        (hz'.trans_le (Finset.min'_le _ _ (hm j)))).le
    · exact (active_sideband_exact_crossing d e w z i hz.le (hd i) hi hi').2.1.mpr
        (hz'.trans_le (Finset.min'_le _ _ (hm i)))
  · intro z hz
    have hz₀ : 0≤z := (hb₀.trans hz).le
    apply sub_pos.mp
    rw [original_covariant_discrepancy d e w z hd he hz₀]
    apply mul_pos (by norm_num)
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
    · by_cases h1 : e j=0
      · simp [thresholdTerm,h1]
      by_cases h2 : w j=0
      · simp [thresholdTerm,h2]
      exact ((active_sideband_exact_crossing d e w z j hz₀ (hd j)
        (lt_of_le_of_ne (he j) (Ne.symm h1)) (lt_of_le_of_ne (hw j) (Ne.symm h2))).2.2.mpr
        ((Finset.le_max' _ _ (hm j)).trans_lt hz)).le
    · exact (active_sideband_exact_crossing d e w z i hz₀ (hd i) hi hi').2.2.mpr
        ((Finset.le_max' _ _ (hm i)).trans_lt hz)

#print axioms original_covariant_discrepancy
#print axioms exact_covariant_static_inertia_loss
#print axioms active_sideband_exact_crossing
#print axioms finite_active_assembly_two_sides
end SAQG.Full.Dynamics.DressedCovariance
