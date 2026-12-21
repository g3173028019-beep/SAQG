import Dynamics.RingSeamLongTail
import Mathlib.Topology.Algebra.Order.Field

/-! Relative asymptotic for a finite signed mass trace. A unique
simple lowest mass with unit coefficient produces the source
first-winding K₁ coefficient, with all heavy and multiple winding
terms controlled relative to that exact Bessel function. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SAQG.Full.Dynamics
set_option maxHeartbeats 900000

def massiveWeightedWind (m l : ℝ) (n : ℕ) : ℝ :=
  seamWindingWeight (n+1:ℕ)*massiveWindingImage m l n

def massiveWeightedSum (m l : ℝ) : ℝ := ∑' n, massiveWeightedWind m l n

private theorem massiveWind_first_pos (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    0 < massiveWindingImage m l 0 := by
  exact massiveWindingImage_pos m l 0 hm hl

theorem massiveWeightedWind_summable (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    Summable (massiveWeightedWind m l) := by
  let q := Real.exp (-(m*l))
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hm hl))
  have hgs : Summable (fun n : ℕ => q^n) :=
    summable_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq.le])
  refine (hgs.mul_left (massiveWindingImage m l 0)).of_norm_bounded ?_
  intro n
  have hi := massiveWindingImage_tail_bound m l n hm hl
  have hp := massiveWindingImage_pos m l n hm hl
  unfold massiveWeightedWind
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hp.le]
  refine (mul_le_of_le_one_left hp.le (seamWindingWeight_abs_le _)).trans (hi.trans_eq ?_)
  unfold q
  rw [← Real.exp_natCast_mul,mul_comm]
  congr 2
  ring

theorem massiveWeightedSum_split (m l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    massiveWeightedSum m l = -(1/2)*massiveWindingImage m l 0 + ∑' n, massTail m l n := by
  unfold massiveWeightedSum
  rw [(massiveWeightedWind_summable m l hm hl).tsum_eq_zero_add]
  have h0 : massiveWeightedWind m l 0 = -(1/2)*massiveWindingImage m l 0 := by
    unfold massiveWeightedWind seamWindingWeight
    norm_num [Real.cos_pi]
  rw [h0]
  rfl

private theorem longExp_toZero (m : ℝ) (hm : 0 < m) :
    Tendsto (fun l : ℝ => Real.exp (-m*l)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hm))

theorem massiveWeightedSum_self_limit (m : ℝ) (hm : 0 < m) :
    Tendsto (fun l => massiveWeightedSum m l/massiveWindingImage m l 0)
      atTop (𝓝 (-(1/2))) := by
  have hE := longExp_toZero m hm
  have hE' : Tendsto (fun l : ℝ => Real.exp (-m*l)/(1-Real.exp (-m*l))) atTop (𝓝 0) := by
    have H := hE.div (hE.const_sub (1:ℝ)) (by norm_num)
    have he : ((fun l : ℝ => Real.exp (-m*l))/(fun l => 1-Real.exp (-m*l))) =
        (fun l => Real.exp (-m*l)/(1-Real.exp (-m*l))) := by funext l; rfl
    rw [he] at H
    simpa only [sub_zero,zero_div] using H
  have hN : Tendsto (fun l => (∑' n, massTail m l n)/massiveWindingImage m l 0) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hE'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
    rw [norm_div,Real.norm_of_nonneg (massiveWind_first_pos m l hm hl).le]
    apply (div_le_iff₀ (massiveWind_first_pos m l hm hl)).2
    rw [mul_comm]
    exact massiveWinding_tail_relative_bound m l hm hl
  have H := hN.const_add (-(1/2):ℝ)
  simp only [add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  rw [massiveWeightedSum_split m l hm hl,add_div,mul_div_assoc,div_self (massiveWind_first_pos m l hm hl).ne',
    mul_one]

theorem massiveWeightedSum_heavier_limit (m m' : ℝ) (hm : 0 < m) (hlt : m < m') :
    Tendsto (fun l => massiveWeightedSum m' l/massiveWindingImage m l 0) atTop (𝓝 0) := by
  have hm' := hm.trans hlt
  have hE := (longExp_toZero (m'-m) (sub_pos.2 hlt)).const_mul (m'/m)
  have hP : Tendsto (fun l => massiveWindingImage m' l 0/massiveWindingImage m l 0) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hE)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
      exact (div_pos (massiveWind_first_pos m' l hm' hl) (massiveWind_first_pos m l hm hl)).le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
      exact (div_le_iff₀ (massiveWind_first_pos m l hm hl)).2
        (heavier_massiveWinding_first_bound m m' l hm hl hlt.le)
  have H := (massiveWeightedSum_self_limit m' hm').mul hP
  simp only [mul_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  field_simp [(massiveWind_first_pos m' l hm' hl).ne']

theorem finiteSignedMassTrace_first_winding
    {ι : Type*} [Fintype ι] [DecidableEq ι] (mass coeff : ι → ℝ) (i₀ : ι)
    (hm : 0 < mass i₀) (hc : coeff i₀ = 1)
    (hgap : ∀ i, i ≠ i₀ → mass i₀ < mass i) :
    Tendsto (fun l => ((8*Real.pi)⁻¹*2*∑ i, coeff i*massiveWeightedSum (mass i) l)/
        (-(mass i₀/(2*Real.pi*l))*windingKOrder 1 (mass i₀*l))) atTop (𝓝 1) := by
  let f := fun (i : ι) l => coeff i*(massiveWeightedSum (mass i) l/massiveWindingImage (mass i₀) l 0)
  have hmj (i : ι) : Tendsto (f i) atTop (𝓝 (if i=i₀ then -(1/2) else 0)) := by
    by_cases he : i=i₀
    · subst i
      simp only [f,hc,one_mul,ite_true]
      exact massiveWeightedSum_self_limit _ hm
    · simp only [f,ite_eq_right he]
      simpa only [mul_zero] using (massiveWeightedSum_heavier_limit (mass i₀) (mass i) hm
        (hgap i he)).const_mul (coeff i)
  have hF := tendsto_finsetSum Finset.univ (fun i _ => hmj i)
  have hlim : (∑ i : ι, if i=i₀ then -(1/2:ℝ) else 0)=-(1/2) := by simp
  rw [hlim] at hF
  have h := hF.const_mul (-2)
  rw [show (-2:ℝ)*-(1/2)=1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  have hp : windingKOrder 1 (mass i₀*l) ≠ 0 := (windingKOne_pos _ (by positivity)).ne'
  unfold f
  simp_rw [← mul_div_assoc,← Finset.sum_div]
  unfold massiveWindingImage
  simp only [Nat.zero_add,Nat.cast_one,one_mul]
  field_simp [hm.ne',hl.ne',hp,Real.pi_ne_zero]
  ring

#print axioms massiveWeightedSum_self_limit
#print axioms massiveWeightedSum_heavier_limit
#print axioms finiteSignedMassTrace_first_winding
end SAQG.Full.Dynamics
