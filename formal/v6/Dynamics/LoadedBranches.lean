import Dynamics.LowestLoadedChart
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! The actual simple finite rank-one spectrum, labelled by bare gaps.
The labels reindex the measured Hermitian spectrum; they do not change the
original eigenvector weights. No continuous eigenframe is assumed. -/
namespace SAQG.Full.Dynamics.LoadedBranches
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedChart
open Set Filter Matrix
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The gap immediately above a bare energy, unbounded for the last pole. -/
def BareSector (S : SpectralPort ι) (j : ι) : Set ℝ :=
  {t | baseGap S j < t ∧ ∀ k, baseGap S j < baseGap S k → t < baseGap S k}

omit [DecidableEq ι] in
theorem sector_avoids (S : SpectralPort ι) (j : ι) {t : ℝ} (ht : t ∈ BareSector S j)
    (k : ι) : t ≠ baseGap S k := by
  rcases lt_or_ge (baseGap S j) (baseGap S k) with hk|hk
  · exact (ht.2 k hk).ne
  · exact (hk.trans_lt ht.1).ne'

omit [DecidableEq ι] in
theorem secular_strictMono_sector (S : SpectralPort ι) (hv : ∀ j, 0 < S.w j)
    (j : ι) : StrictMonoOn (secular S) (BareSector S j) := by
  intro u hu v hv' huv
  unfold secular
  apply Finset.sum_lt_sum
  · intro k _
    have hP : 0 < (baseGap S k-v)*(baseGap S k-u) := by
      rcases lt_or_ge (baseGap S j) (baseGap S k) with hk|hk
      · exact mul_pos (sub_pos.mpr (hv'.2 k hk)) (sub_pos.mpr (hu.2 k hk))
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hk.trans_lt hv'.1))
          (sub_neg.mpr (hk.trans_lt hu.1))
    have hn := sub_ne_zero.mpr (sector_avoids S j hv' k).symm
    have hm := sub_ne_zero.mpr (sector_avoids S j hu k).symm
    rw [← sub_nonneg,div_sub_div _ _ hn hm]
    exact div_nonneg (by nlinarith [mul_pos (hv k) (sub_pos.mpr huv)]) hP.le
  · refine ⟨j,Finset.mem_univ _,?_⟩
    have hn := sub_neg.mpr hv'.1
    have hm := sub_neg.mpr hu.1
    rw [← sub_pos,div_sub_div _ _ hn.ne hm.ne]
    exact div_pos (by nlinarith [mul_pos (hv j) (sub_pos.mpr huv)])
      (mul_pos_of_neg_of_neg hn hm)

private theorem actual_has_sector (S : SpectralPort ι) {c : ℝ} (hc : 0 < c)
    (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) (i : ι) :
    ∃ j, (loadedPort S c hc.le).mass i ∈ BareSector S j := by
  classical
  let t := (loadedPort S c hc.le).mass i
  have hl : ∃ j, baseGap S j < t := by
    by_contra! h
    have hG : 0 ≤ secular S t := Finset.sum_nonneg fun j _ =>
      div_nonneg (S.w_nonneg j) (sub_nonneg.mpr (h j))
    exact (not_le_of_gt (neg_lt_zero.mpr (inv_pos.mpr hc)))
      ((loaded_secular_equation S c hc hv hd i) ▸ hG)
  let L := Finset.univ.filter (fun j => baseGap S j < t)
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image L (baseGap S)
    (by obtain ⟨j,hj⟩ := hl; exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩)
  refine ⟨k,(Finset.mem_filter.mp hk).2,fun j hj => ?_⟩
  by_contra! hj'
  have hJ : baseGap S j < t :=
    lt_of_le_of_ne hj' (loaded_eigenvalue_avoids_base S c hc hv hd i j).symm
  exact (not_lt_of_ge (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJ⟩))) hj

private def lowerLabel (S : SpectralPort ι) {c : ℝ} (hc : 0 < c)
    (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) (i : ι) : ι :=
  Classical.choose (actual_has_sector S hc hv hd i)

private theorem lowerLabel_spec (S : SpectralPort ι) {c : ℝ} (hc : 0 < c)
    (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) (i : ι) :
    (loadedPort S c hc.le).mass i ∈ BareSector S (lowerLabel S hc hv hd i) :=
  Classical.choose_spec (actual_has_sector S hc hv hd i)

/-- At positive load the actual finite eigenframe is in bijection with
the ordered bare gaps. In particular there is exactly one eigenvalue
in each intervening gap and exactly one above the last pole. -/
def loadedLabels (S : SpectralPort ι) {c : ℝ} (hc : 0 < c)
    (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) : ι ≃ ι := by
  let f := lowerLabel S hc hv hd
  have hi : Function.Injective f := by
    intro i k h
    have H₁ := lowerLabel_spec S hc hv hd i
    have H₂ := lowerLabel_spec S hc hv hd k
    change (loadedPort S c hc.le).mass i ∈ BareSector S (f i) at H₁
    change (loadedPort S c hc.le).mass k ∈ BareSector S (f k) at H₂
    rw [← h] at H₂
    apply loaded_simple S c hc hv hd
    exact (secular_strictMono_sector S hv (f i)).injOn H₁ H₂
      ((loaded_secular_equation S c hc hv hd i).trans
        (loaded_secular_equation S c hc hv hd k).symm)
  exact (Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩).symm

theorem labelled_mass_in_sector (S : SpectralPort ι) {c : ℝ} (hc : 0 < c)
    (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) (j : ι) :
    (loadedPort S c hc.le).mass (loadedLabels S hc hv hd j) ∈ BareSector S j := by
  let f := loadedLabels S hc hv hd
  have he : lowerLabel S hc hv hd (f j) = j := f.symm_apply_apply j
  have H := lowerLabel_spec S hc hv hd (f j)
  rw [he] at H
  exact H

private theorem zero_range (S : SpectralPort ι) :
    range (loadedPort S 0 le_rfl).mass = range (baseGap S) := by
  have hD : loadedSquaredMass S 0 = diagonal (baseGap S) := by
    simp [loadedSquaredMass,baseGap]
  change range (loaded_posDef S 0 le_rfl).isHermitian.eigenvalues = _
  rw [← Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues,hD,spectrum_diagonal]

private theorem zero_has_label (S : SpectralPort ι) (i : ι) :
    ∃ j, baseGap S j = (loadedPort S 0 le_rfl).mass i := by
  change (loadedPort S 0 le_rfl).mass i ∈ range (baseGap S)
  rw [← zero_range]
  exact Set.mem_range_self i

/-- The bare label at zero load is determined by equality of actual
loaded and bare squared masses. -/
def zeroLabels (S : SpectralPort ι) (hd : Function.Injective (baseGap S)) : ι ≃ ι := by
  let f (i : ι) : ι := Classical.choose (zero_has_label S i)
  have hf (i : ι) : baseGap S (f i) = (loadedPort S 0 le_rfl).mass i :=
    Classical.choose_spec (zero_has_label S i)
  have hs : Function.Surjective f := by
    intro j
    have hj : baseGap S j ∈ range (loadedPort S 0 le_rfl).mass := by
      rw [zero_range]; exact Set.mem_range_self j
    obtain ⟨i,hi⟩ := hj
    exact ⟨i,hd ((hf i).trans hi)⟩
  exact (Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs,hs⟩).symm

theorem labelled_zero_mass (S : SpectralPort ι) (hd : Function.Injective (baseGap S)) (j : ι) :
    (loadedPort S 0 le_rfl).mass (zeroLabels S hd j) = baseGap S j := by
  let f := zeroLabels S hd
  have h : baseGap S (f.symm (f j)) = (loadedPort S 0 le_rfl).mass (f j) :=
    Classical.choose_spec (zero_has_label S (f j))
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

def physicalLabels (S : SpectralPort ι) (hv : ∀ j, 0 < S.w j)
    (hd : Function.Injective (baseGap S)) (c : ℝ) : ι ≃ ι :=
  if hc : 0 < c then loadedLabels S hc hv hd else zeroLabels S hd

def branch (S : SpectralPort ι) (hv : ∀ j, 0 < S.w j)
    (hd : Function.Injective (baseGap S)) (j : ι) (c : ℝ) : ℝ :=
  if hc : 0 ≤ c then (loadedPort S c hc).mass (physicalLabels S hv hd c j) else baseGap S j

def projector (S : SpectralPort ι) (hv : ∀ j, 0 < S.w j)
    (hd : Function.Injective (baseGap S)) (j : ι) (c : ℝ) : ℝ :=
  if hc : 0 ≤ c then (loadedPort S c hc).p (physicalLabels S hv hd c j) else S.w j

theorem branch_eq (S : SpectralPort ι) (hv : ∀ j, 0 < S.w j)
    (hd : Function.Injective (baseGap S)) (j : ι) {c : ℝ} (hc : 0 ≤ c) :
    branch S hv hd j c = (loadedPort S c hc).mass (physicalLabels S hv hd c j) := dite_eq_left hc

theorem projector_eq (S : SpectralPort ι) (hv : ∀ j, 0 < S.w j)
    (hd : Function.Injective (baseGap S)) (j : ι) {c : ℝ} (hc : 0 ≤ c) :
    projector S hv hd j c = (loadedPort S c hc).p (physicalLabels S hv hd c j) := dite_eq_left hc

theorem branch_zero (S : SpectralPort ι) (hv : ∀ j, 0 < S.w j)
    (hd : Function.Injective (baseGap S)) (j : ι) :
    branch S hv hd j 0 = baseGap S j := by
  rw [branch_eq S hv hd j le_rfl, physicalLabels,dite_eq_right (lt_irrefl _),labelled_zero_mass]

theorem branch_in_sector (S : SpectralPort ι) (hv : ∀ j, 0 < S.w j)
    (hd : Function.Injective (baseGap S)) (j : ι) {c : ℝ} (hc : 0 < c) :
    branch S hv hd j c ∈ BareSector S j := by
  rw [branch_eq S hv hd j hc.le,physicalLabels,dite_eq_left hc]
  exact labelled_mass_in_sector S hc hv hd j

theorem branch_secular (S : SpectralPort ι) (hv : ∀ j, 0 < S.w j)
    (hd : Function.Injective (baseGap S)) (j : ι) {c : ℝ} (hc : 0 < c) :
    secular S (branch S hv hd j c) = -c⁻¹ := by
  rw [branch_eq S hv hd j hc.le]
  exact loaded_secular_equation S c hc hv hd _

theorem branch_spec (S : SpectralPort ι) (hv : ∀ j, 0 < S.w j)
    (hd : Function.Injective (baseGap S)) (j : ι) {c t : ℝ} (hc : 0 < c)
    (hb : t ∈ BareSector S j) (hG : secular S t = -c⁻¹) :
    t = branch S hv hd j c :=
  (secular_strictMono_sector S hv j).injOn hb (branch_in_sector S hv hd j hc)
    (hG.trans (branch_secular S hv hd j hc).symm)

theorem branch_strictMono_pos (S : SpectralPort ι) (hv : ∀ j, 0 < S.w j)
    (hd : Function.Injective (baseGap S)) (j : ι) :
    StrictMonoOn (branch S hv hd j) (Ioi 0) := by
  intro c hc d hd' hcd
  have h₁ := branch_in_sector S hv hd j hc
  have h₂ := branch_in_sector S hv hd j hd'
  have he₁ := branch_secular S hv hd j hc
  have he₂ := branch_secular S hv hd j hd'
  apply (secular_strictMono_sector S hv j).lt_iff_lt h₁ h₂ |>.mp
  rw [he₁,he₂,neg_lt_neg_iff]
  exact inv_lt_inv₀ hd' hc |>.mpr hcd

#print axioms labelled_mass_in_sector
#print axioms labelled_zero_mass
#print axioms branch_spec
#print axioms branch_strictMono_pos

end
end SAQG.Full.Dynamics.LoadedBranches
