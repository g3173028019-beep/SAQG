import Dynamics.AxialSpeciesCost
import Dynamics.AxialEulerBudget

/-! §24 aligned originals: compute the measured singlet contribution
from the actual line windows and derive the two-sided source budget
from positivity of the common kinetic form. -/
noncomputable section
namespace SAQG.Full.Dynamics.AxialWindow
open PressureLineMoments

theorem original_same_preparation_aligned_budget
    {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    (m L A R F : ℝ) (t : ι→ℝ) (g : κ→Fin 4→ℝ)
    (hA : 0<A) (hm : 0<m) (hL : 4*m<L^2)
    (ht : ∀ i, 0<t i ∧ t i≤m) (hg : ∀ i j, 0<g i j ∧ g i j≤m)
    (W : (ι⊕κ)→ℝ) (X : η→ℝ)
    (htW : ∀ i, (W (.inl i))^2=2*(scalarWindow (t i) L+majWindow (t i) L)/A)
    (hgW : ∀ i, (W (.inr i))^2=
      (scalarWindow (g i 0) L+scalarWindow (g i 1) L+
       majWindow (g i 2) L+majWindow (g i 3) L)/(3*A))
    (hKin : ∀ h q, 0 ≤ localKinetic R W h q)
    (hReserve : ∀ h q, 0 ≤ localKinetic (F-R) X h q) :
    let nT := (Fintype.card ι:ℝ)/A
    let nG := (Fintype.card κ:ℝ)/A
    speed m (L^2)*(nT/(4*Real.pi)+nG/(12*Real.pi))≤R ∧ R≤F := by
  intro nT nG
  have hW := (original_axial_available_weight R W).1 hKin
  have hX := (original_axial_available_weight (F-R) X).1 hReserve
  have hnX : 0≤∑ i, (X i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_,sub_nonneg.mp (hnX.trans hX)⟩
  calc
    _ = (∑ _ : ι, 2*(speed m (L^2)/(8*Real.pi))/A)+
         (∑ _ : κ, (2*speed m (L^2)/(8*Real.pi))/(3*A)) := by
      unfold nT nG
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      
      ring
    _ ≤ ∑ i : ι⊕κ, (W i)^2 := by
      rw [Fintype.sum_sum_type]
      apply add_le_add
      · apply Finset.sum_le_sum
        intro i _
        rw [htW]
        have hb := literal_cutoff_weight_mono (t i) m L (ht i).1 (ht i).2 hL
        have hM := literal_cutoff_paired_line_weight m L hm hL
        rw [hM] at hb
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hA.le
      · apply Finset.sum_le_sum
        intro i _
        rw [hgW]
        exact div_le_div_of_nonneg_right
          (actual_four_species_axial_cost (g i 0) (g i 1) (g i 2) (g i 3) m L
            (hg i 0).1 (hg i 1).1 (hg i 2).1 (hg i 3).1
            (hg i 0).2 (hg i 1).2 (hg i 2).2 (hg i 3).2 hL) (by positivity)
    _ ≤ R := hW

#print axioms original_same_preparation_aligned_budget
end SAQG.Full.Dynamics.AxialWindow
