import Dynamics.RingSeamLongCorners
import Dynamics.RingSeamLongTail

/-! Exact all-winding sum of the original four continuously loaded
matrix traces. No truncation to a dominant winding in this identity. -/
noncomputable section
open Set Filter MeasureTheory SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics

set_option maxHeartbeats 900000

def seamCornerWeightedWind (m l : ℝ) (n : ℕ) : ℝ :=
  seamWindingWeight (n+1:ℕ)*seamOriginalMassImage m l n

def seamCornerWeightedSum (m l : ℝ) : ℝ := ∑' n, seamCornerWeightedWind m l n

private theorem seamCornerWeightedWind_summable (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    Summable (seamCornerWeightedWind m l) := by
  let q := Real.exp (-(m*l))
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hm hl))
  have hgs : Summable (fun n : ℕ => q^n) :=
    summable_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq.le])
  refine (hgs.mul_left (massiveWindingImage m l 0)).of_norm_bounded ?_
  intro n
  have hi := massiveWindingImage_tail_bound m l n hm hl
  have hp := massiveWindingImage_pos m l n hm hl
  unfold seamCornerWeightedWind
  change ‖seamWindingWeight (n+1:ℕ)*massiveWindingImage m l n‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hp.le]
  refine (mul_le_of_le_one_left hp.le (seamWindingWeight_abs_le _)).trans (hi.trans_eq ?_)
  unfold q
  rw [← Real.exp_natCast_mul,mul_comm]
  congr 2
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem original_seam_long_excess_raw_corner_sum (S : SpectralPort ι)
    (x a b δ l : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hl : 0 < l) :
    let P := loadedAxialHeat S x a b δ ha hb hδ hg
    seamMeanDensity P l-infiniteRingDensity P =
      (8*Real.pi)⁻¹*2*(∑ j : SeamMassCorner×ι, seamCornerSign j.1 *
        seamCornerWeightedSum (seamCornerMass S x a b hx ha.le hb.le j) l) := by
  intro P
  let μ := seamCornerMass S x a b hx ha.le hb.le
  let g := fun w : ℤ => seamWindingWeight w*ringImage P w l
  have hgS : Summable g := by
    have hs := windingEnergy_summable P 0 l hl
    simp only [mul_zero,Real.cos_zero,one_mul] at hs
    have he (w : ℤ) : g w =
        (1/4)*(ringImage P w l+3*(Real.cos ((w:ℝ)*Real.pi)*ringImage P w l)) := by
      unfold g seamWindingWeight
      ring
    rw [show g = (fun w => (1/4)*(ringImage P w l+3*(Real.cos ((w:ℝ)*Real.pi)*ringImage P w l))) from funext he]
    exact (hs.add ((windingEnergy_summable P Real.pi l hl).mul_left 3)).mul_left _
  have hgE : g.Even := by
    intro w
    simp [g,seamWindingWeight,ringImage,ringImageBody,ringRadius]
  have hg0 : g 0 = ∫ t, P.H t ∂ringTime := by
    unfold g seamWindingWeight ringImage ringImageBody ringRadius
    simp <;> ring
  rw [seamMeanDensity_images P l hl]
  change (8*Real.pi)⁻¹ * (∑' w : ℤ, g w) - infiniteRingDensity P = _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hgE hgS,hg0,infiniteRingDensity,two_nsmul]
  let gN := fun n : ℕ => g (n:ℤ)
  have hgN : (∑' n : ℕ+, g n) = ∑' n : ℕ, g ((n+1:ℕ):ℤ) := by
    simpa only [gN] using (tsum_pnat_eq_tsum_succ (f:=gN))
  rw [hgN]
  have he (n : ℕ) : g ((n+1:ℕ):ℤ) =
      ∑ j : SeamMassCorner×ι, seamCornerSign j.1*seamCornerWeightedWind (μ j) l n := by
    unfold g
    rw [original_ring_whole_positive_winding_corner_image S x a b δ l n hx ha hb hδ hg hl,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    unfold seamCornerWeightedWind μ
    ring
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun j _ => (seamCornerWeightedWind_summable (μ j) l
    (seamCornerMass_pos _ _ _ _ _ _ _ _) hl).mul_left (seamCornerSign j.1))]
  simp only [tsum_mul_left,seamCornerWeightedSum,μ]
  ring

#print axioms original_seam_long_excess_raw_corner_sum
end SAQG.Full.Dynamics
