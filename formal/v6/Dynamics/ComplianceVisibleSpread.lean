import Dynamics.ComplianceMeasuredCalibration

/-! §20: genuinely distinct visible masses prevent the physical guide
Stieltjes measure from being a single atom at its basal gap. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SAQG.Full.Dynamics.ComplianceCone

private def doubleTotal (xs : List (Level ℝ)) (f : Level ℝ → Level ℝ → ℝ) : ℝ :=
  total xs (fun i => total xs (f i))

private theorem doubleTotal_add (xs : List (Level ℝ)) (f g : Level ℝ → Level ℝ → ℝ) :
    doubleTotal xs (fun i j => f i j+g i j) = doubleTotal xs f+doubleTotal xs g := by
  unfold doubleTotal
  rw [← total_add]
  exact total_congr _ _ _ fun i _ => total_add _ _ _

private theorem doubleTotal_mul (xs : List (Level ℝ)) (f : Level ℝ → Level ℝ → ℝ) (c : ℝ) :
    doubleTotal xs (fun i j => f i j*c) = doubleTotal xs f*c := by
  unfold doubleTotal
  rw [← total_mul]
  exact total_congr _ _ _ (fun i _ => total_mul _ _ _)

private theorem doubleTotal_swap (xs : List (Level ℝ)) (f : Level ℝ → Level ℝ → ℝ) :
    doubleTotal xs (fun i j => f j i)=doubleTotal xs f :=
  total_swap _ _ _

private theorem two_moment_defect (xs : List (Level ℝ)) (w r : Level ℝ → ℝ) :
    2*((total xs w)*(total xs (fun j => w j*(r j)^2))-(total xs (fun j => w j*r j))^2) =
      doubleTotal xs (fun i j => w i*w j*(r i-r j)^2) := by
  let A := fun (i j : Level ℝ) => w i*(w j*(r j)^2)
  let B := fun (i j : Level ℝ) => (w i*r i)*(w j*r j)
  have he : ∀ i j, w i*w j*(r i-r j)^2 = (A i j + A j i) + B i j*(-2) := by
    intro i j
    unfold A B
    ring
  simp_rw [he,doubleTotal_add,doubleTotal_mul,doubleTotal_swap xs A]
  unfold doubleTotal A B
  simp_rw [total_prod]
  ring


private theorem actual_portWeight_pos (P : Support ℝ) (j : Level ℝ)
    (hj : j ∈ P.levels) (hw : 0 < j.weight) : 0 < portWeight P j := by
  unfold portWeight
  apply mul_pos (by norm_num : 0 < (2:ℝ))
  apply total_pos _ _
  · intro k hk
    unfold pairWeight
    have hjm := j.mass_pos
    have hkm := k.mass_pos
    have hkw := k.weight_nonneg
    positivity
  · refine ⟨j,hj,?_⟩
    unfold pairWeight
    have hjm := j.mass_pos
    positivity

theorem visible_guide_two_moment_strict (P : Support ℝ)
    (hvis : ∃ i ∈ P.levels, ∃ j ∈ P.levels,
      0 < i.weight ∧ 0 < j.weight ∧ i.mass ≠ j.mass) :
    (guideMom P 0 1)^2 < guideMom P 0 2 := by
  let w := portWeight P
  let r := fun j : Level ℝ => ((0:ℝ)+j.mass^2)⁻¹
  obtain ⟨i,hi,j,hj,hwi,hwj,hn⟩ := hvis
  have hd : r i ≠ r j := by
    unfold r
    rw [zero_add,zero_add]
    intro he
    have hm := inv_injective he
    rcases (sq_eq_sq_iff_eq_or_eq_neg).1 hm with h | h
    · exact hn h
    · linarith [i.mass_pos,j.mass_pos]
  have hwi' := actual_portWeight_pos P i hi hwi
  have hwj' := actual_portWeight_pos P j hj hwj
  have E : 0 < doubleTotal P.levels (fun i j => w i*w j*(r i-r j)^2) := by
    unfold doubleTotal
    apply total_pos _ _
    · intro k hk
      apply total_nonneg _ _
      intro t ht
      exact mul_nonneg (mul_nonneg (portWeight_nonneg P k) (portWeight_nonneg P t)) (sq_nonneg _)
    · refine ⟨i,hi,?_⟩
      apply total_pos _ _
      · intro k hk
        exact mul_nonneg (mul_nonneg hwi'.le (portWeight_nonneg P k)) (sq_nonneg _)
      · exact ⟨j,hj,mul_pos (mul_pos hwi' hwj') (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))⟩
  rw [← two_moment_defect P.levels w r,show total P.levels w = 1 from portWeight_normalized P,
    one_mul] at E
  simpa only [guideMom,w,r,pow_one] using (show
    (total P.levels (fun j => w j*r j))^2 < total P.levels (fun j => w j*r j^2) by linarith)

theorem visible_guide_measure_not_single_atom (P : Support ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2)
    (hvis : ∃ i ∈ P.levels, ∃ j ∈ P.levels,
      0 < i.weight ∧ 0 < j.weight ∧ i.mass ≠ j.mass) :
    (guideCDF P δ hδ hg).measure {y | y ≠ guideF P 0} ≠ 0 := by
  let ν := (guideCDF P δ hδ hg).measure
  let s := guideF P 0
  have H := visible_guide_two_moment_strict P hvis
  have h₁ : 0 ≤ (guideMom P 0 1)^2 := sq_nonneg _
  have h₂ : 0 < guideMom P 0 2 := h₁.trans_lt H
  have hb : ((guideMom P 0 1)^2)/(guideMom P 0 2) < 1 := (div_lt_one h₂).2 H
  have hA := guide_measure_edge_atom P δ hδ hg
  change ν {s} = ENNReal.ofReal ((guideMom P 0 2 / (guideMom P 0 1)^2)⁻¹) at hA
  rw [inv_div] at hA
  have hl : ν {s} < 1 := by
    rw [hA,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 hb
  intro E
  have hSplit := measure_add_measure_compl (μ:=ν) (measurableSet_singleton s)
  change ν {s}ᶜ = 0 at E
  rw [E,add_zero,show ν univ=1 from guide_measure_unit P δ hδ hg] at hSplit
  exact hl.ne hSplit

#print axioms visible_guide_two_moment_strict
#print axioms visible_guide_measure_not_single_atom
end SAQG.Full.Dynamics.ComplianceCone
