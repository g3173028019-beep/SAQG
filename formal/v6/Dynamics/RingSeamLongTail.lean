import Dynamics.RingSeamLongImage
import Dynamics.RingSeamImages

/-! The short normalized estimate that suffices for the positive-winding
first-image leading coefficient at one mass. It also shows exponential
subordination of a heavier massive first image. Identifying a simple
lowest *visible* branch in the original four spectral traces is a
separate step. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SAQG.Full.Dynamics
set_option maxHeartbeats 950000

def massiveWindingImage (m l : ℝ) (n : ℕ) : ℝ :=
  (4*m/((n+1:ℕ)*l))*windingKOrder 1 (((n+1:ℕ):ℝ)*(m*l))

theorem massiveWindingImage_pos (m l : ℝ) (n : ℕ) (hm : 0 < m) (hl : 0 < l) :
    0 < massiveWindingImage m l n := by
  unfold massiveWindingImage
  positivity [windingKOne_pos (((n+1:ℕ):ℝ)*(m*l)) (by positivity)]

theorem massiveWindingImage_tail_bound (m l : ℝ) (n : ℕ) (hm : 0 < m) (hl : 0 < l) :
    massiveWindingImage m l n ≤ Real.exp (-(n:ℝ)*(m*l))*massiveWindingImage m l 0 := by
  have hz := mul_pos hm hl
  have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hnz : m*l ≤ ((n+1:ℕ):ℝ)*(m*l) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hn hz.le
  have hK := windingKOne_ratio_decay (m*l) (((n+1:ℕ):ℝ)*(m*l)) hz hnz
  rw [show ((n+1:ℕ):ℝ)*(m*l)-m*l=(n:ℝ)*(m*l) by push_cast; ring] at hK
  rw [show -((n:ℝ)*(m*l)) = -(n:ℝ)*(m*l) by ring] at hK
  unfold massiveWindingImage
  simp only [Nat.zero_add,Nat.cast_one,one_mul]
  have hc : 4*m/(((n+1:ℕ):ℝ)*l) ≤ 4*m/l :=
    div_le_div_of_nonneg_left (by positivity) hl (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hn hl.le)
  calc
    _ ≤ (4*m/l) * (Real.exp (-(n:ℝ)*(m*l))*windingKOrder 1 (m*l)) :=
      mul_le_mul hc hK (windingKOne_pos _ (by positivity)).le (by positivity)
    _ = _ := by ring

theorem seamWindingWeight_abs_le (w : ℤ) : |seamWindingWeight w| ≤ 1 := by
  rw [abs_le,seamWindingWeight]
  have h := abs_le.1 (Real.abs_cos_le_one ((w:ℝ)*Real.pi))
  constructor <;> linarith [h.1,h.2]

def massTail (m l : ℝ) (n : ℕ) : ℝ :=
  seamWindingWeight (n+2:ℕ)*massiveWindingImage m l (n+1)

theorem massiveWinding_tail_relative_bound (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    ‖∑' n, massTail m l n‖ ≤
      massiveWindingImage m l 0 * (Real.exp (-m*l)/(1-Real.exp (-m*l))) := by
  let q := Real.exp (-(m*l))
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hm hl))
  have hgs : Summable (fun n : ℕ => q^n) :=
    summable_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq.le])
  have hsum : Summable (fun n : ℕ => (massiveWindingImage m l 0*q)*q^n) :=
    hgs.mul_left _
  have hle (n : ℕ) : ‖massTail m l n‖ ≤ (massiveWindingImage m l 0*q)*q^n := by
    unfold massTail
    rw [norm_mul,Real.norm_eq_abs (seamWindingWeight _),Real.norm_of_nonneg (massiveWindingImage_pos _ _ _ hm hl).le]
    refine (mul_le_of_le_one_left (massiveWindingImage_pos _ _ _ hm hl).le (seamWindingWeight_abs_le _)).trans ?_
    refine (massiveWindingImage_tail_bound m l (n+1) hm hl).trans_eq ?_
    have hx : Real.exp (-((n+1:ℕ):ℝ)*(m*l)) = q*q^n := by
      unfold q
      rw [← Real.exp_natCast_mul,← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hx]
    ring
  have h := (norm_tsum_le_tsum_norm (hsum.of_norm_bounded (by simpa only [norm_norm] using hle))).trans
    ((hsum.of_norm_bounded (by simpa only [norm_norm] using hle)).tsum_le_tsum hle hsum)
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq.le])] at h
  simpa only [q,neg_mul,div_eq_mul_inv,mul_assoc] using h

theorem heavier_massiveWinding_first_bound (m m' l : ℝ) (hm : 0 < m) (hl : 0 < l)
    (hle : m ≤ m') :
    massiveWindingImage m' l 0 ≤ (m'/m)*Real.exp (-(m'-m)*l)*massiveWindingImage m l 0 := by
  have hm' := hm.trans_le hle
  have h := windingKOne_ratio_decay (m*l) (m'*l) (by positivity)
    (mul_le_mul_of_nonneg_right hle hl.le)
  unfold massiveWindingImage
  simp only [Nat.zero_add,Nat.cast_one,one_mul]
  have hcoef : 4*m'/l = (m'/m)*(4*m/l) := by field_simp [hm.ne']
  rw [show m'*l-m*l=(m'-m)*l by ring] at h
  rw [show -((m'-m)*l) = -(m'-m)*l by ring] at h
  calc
    _ ≤ (4*m'/l)*(Real.exp (-(m'-m)*l)*windingKOrder 1 (m*l)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [hcoef]; ring

#print axioms massiveWinding_tail_relative_bound
#print axioms heavier_massiveWinding_first_bound
end SAQG.Full.Dynamics
