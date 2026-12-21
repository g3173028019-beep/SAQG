import Dynamics.OrderedPairSlopeScalar
import Dynamics.LoadedPair
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Assemble the manuscript's radial slope over the actual finite
spectral weights of the same dressed resolvent. -/
namespace SAQG.Full.Dynamics
open Set Filter MeasureTheory SAQG.Quantum
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

private theorem shifted_square_integrable (d : ℝ) (hd : 0<d) :
    IntegrableOn (fun t : ℝ => ((t+d)^2)⁻¹) (Ioi (0:ℝ)) := by
  let f := fun t : ℝ => (t^2)⁻¹
  have hm : (fun t : ℝ => t+d) '' Ioi 0 = Ioi d := by
    ext t; constructor
    · rintro ⟨x,hx,rfl⟩
      change d<x+d
      linarith [show 0<x from hx]
    · intro ht
      exact ⟨t-d,by change 0<t-d; linarith [show d<t from ht],by ring⟩
  have hF := (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hd).congr_fun
    (g:=f) (fun t ht => by
      change t ^ (-2:ℝ) = (t^2)⁻¹
      rw [Real.rpow_neg (by linarith [show d<t from ht]),Real.rpow_two])
    measurableSet_Ioi
  have hD : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt (fun t : ℝ => t+d) (1:ℝ) (Ioi 0) t :=
    fun t _ => by simpa using ((hasDerivAt_id t).add_const d).hasDerivWithinAt
  have hInj : InjOn (fun t : ℝ => t+d) (Ioi 0) := (add_left_injective d).injOn
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hD hInj f).1 (hm.symm ▸ hF)
  simpa [f] using h

private theorem radial_two_gap_integrable (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    IntegrableOn (fun L : ℝ => L/((L+a)^2*(L+b)^2)) (Ioi (0:ℝ)) := by
  have hm : Measurable (fun L : ℝ => L/((L+a)^2*(L+b)^2)) := by fun_prop
  refine (shifted_square_integrable a ha |>.const_mul b⁻¹).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  have hLp : 0<L := hL
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hB : L*b ≤ (L+b)^2 := by nlinarith
  calc
    _ = (L/(L+b)^2) * ((L+a)^2)⁻¹ := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    _ ≤ b⁻¹ * ((L+a)^2)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← one_div b]
      exact (div_le_div_iff₀ (pow_pos (add_pos hLp hb) 2) hb).2 (by simpa using hB)

section Finite
variable {ι : Type*} [Fintype ι]

def dressedFiniteKernel (p d : ι → ℝ) (L : ℝ) : ℝ :=
  ∑ i, p i/(L+d i)

theorem dressedFiniteKernel_hasDerivAt (p d : ι → ℝ) (hd : ∀ i, 0<d i) {L : ℝ} (hL : 0≤L) :
    HasDerivAt (dressedFiniteKernel p d) (-(∑ i, p i/(L+d i)^2)) L := by
  unfold dressedFiniteKernel
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have hden : L+d i ≠ 0 := (add_pos_of_nonneg_of_pos hL (hd i)).ne'
  have H := (hasDerivAt_const L (p i)).div ((hasDerivAt_id L).add_const (d i)) hden
  change HasDerivAt ((fun _ : ℝ => p i) / fun t => id t+d i)
      (-(p i/(L+d i)^2)) L
  simpa only [id_eq,zero_mul,mul_one,zero_sub,neg_div] using H

theorem finite_pair_radial_slope_matches_feynman (p d : ι → ℝ) (hd : ∀ i, 0<d i) :
    (∫ L in Ioi (0:ℝ), L*(deriv (dressedFiniteKernel p d) L)^2) =
      ∑ i, ∑ j, p i*p j*(∫ t in (0:ℝ)..1,
         t*(1-t)/(d j+(d i-d j)*t)^2) := by
  have e :
      (∫ L in Ioi (0:ℝ), L*(deriv (dressedFiniteKernel p d) L)^2) =
      ∫ L in Ioi (0:ℝ), ∑ i, ∑ j, p i*p j*(L/((L+d i)^2*(L+d j)^2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro L hL
    dsimp only
    rw [(dressedFiniteKernel_hasDerivAt p d hd hL.le).deriv, neg_sq, pow_two,Finset.sum_mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hi : L+d i ≠ 0 := (add_pos hL (hd i)).ne'
    have hj : L+d j ≠ 0 := (add_pos hL (hd j)).ne'
    field_simp [hi, hj]
  rw [e, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    (radial_two_gap_integrable _ _ (hd i) (hd j)).const_mul _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (radial_two_gap_integrable _ _ (hd i) (hd j)).const_mul _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,two_gap_radial_squared_equals_feynman_slope _ _ (hd i) (hd j)]
end Finite

#print axioms finite_pair_radial_slope_matches_feynman
end
end SAQG.Full.Dynamics
