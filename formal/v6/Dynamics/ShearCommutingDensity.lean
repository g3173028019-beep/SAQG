import Dynamics.ShearCommutingTransfer
import Dynamics.PairDensity
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! §15.2, exact product-rectangle evaluation at every timelike s>0,
including when the diagonal threshold crosses either or both load faces.
The integrable singularity at the square-root threshold is treated by
positive-part primitives, not by differentiating through it as a C² function. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped Topology Interval BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 800000

private theorem positive_part_power_interval (p l r : ℝ) (P : -1<p) (PN : p≠0) (LR : l≤r) :
    IntervalIntegrable (fun x : ℝ => (max 0 x)^p) volume l r ∧
      (∫ x in l..r,(max 0 x)^p) = ((max 0 r)^(p+1)-(max 0 l)^(p+1))/(p+1) := by
  have JP : p+1≠0 := by linarith
  have LP (a b : ℝ) (h : a≤b) (B : b≤0) :
      IntervalIntegrable (fun x : ℝ => (max 0 x)^p) volume a b ∧
        (∫ x in a..b,(max 0 x)^p)=0 := by
    have H : EqOn (fun _ : ℝ => (0:ℝ)) (fun x => (max 0 x)^p) (uIoo a b) := by
      rw [uIoo_of_le h]
      intro x X
      change (0:ℝ)=(max 0 x)^p
      rw [max_eq_left (X.2.le.trans B),Real.zero_rpow PN]
    exact ⟨(continuous_const.intervalIntegrable a b).congr_uIoo H,by
      rw [intervalIntegral.integral_congr_uIoo H.symm,intervalIntegral.integral_zero]⟩
  have RP (a b : ℝ) (h : a≤b) (A : 0≤a) :
      IntervalIntegrable (fun x : ℝ => (max 0 x)^p) volume a b ∧
        (∫ x in a..b,(max 0 x)^p) = (b^(p+1)-a^(p+1))/(p+1) := by
    have H : EqOn (fun x : ℝ => x^p) (fun x => (max 0 x)^p) (uIoo a b) := by
      rw [uIoo_of_le h]
      intro x X
      change x^p=(max 0 x)^p
      rw [max_eq_right (A.trans X.1.le)]
    exact ⟨(intervalIntegral.intervalIntegrable_rpow' P).congr_uIoo H,by
      rw [intervalIntegral.integral_congr_uIoo H.symm,integral_rpow (Or.inl P)]⟩
  by_cases R : r≤0
  · have L := LP l r LR R
    exact ⟨L.1,by rw [L.2,max_eq_left R,max_eq_left (LR.trans R),sub_self,zero_div]⟩
  by_cases L : 0≤l
  · simpa only [max_eq_right L,max_eq_right (L.trans LR)] using RP l r LR L
  have LL := LP l 0 (le_of_not_ge L) le_rfl
  have RR := RP 0 r (le_of_not_ge R) le_rfl
  refine ⟨LL.1.trans RR.1,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals LL.1 RR.1,LL.2,RR.2,zero_add,
    max_eq_left (le_of_not_ge L),max_eq_right (le_of_not_ge R)]

private theorem cutoff_half_power_load (ε b p : ℝ) (B : 0≤b) (P : -1<p) (PN : p≠0) :
    (∫ v in (0:ℝ)..b,(max 0 (ε-4*v))^p)=
      ((max 0 ε)^(p+1)-(max 0 (ε-4*b))^(p+1))/(4*(p+1)) := by
  have h := intervalIntegral.integral_comp_sub_mul (a:=0) (b:=b)
    (f:=fun z : ℝ => (max 0 z)^p) (show (4:ℝ)≠0 by norm_num) ε
  rw [mul_zero,sub_zero,smul_eq_mul,
    (positive_part_power_interval p (ε-4*b) ε P PN (by linarith)).2] at h
  rw [h]
  field_simp [show p+1≠0 by linarith]

private theorem positive_part_sqrt (x : ℝ) : Real.sqrt x=Real.sqrt (max 0 x) := by
  by_cases H : 0≤x
  · rw [max_eq_right H]
  · rw [max_eq_left (le_of_not_ge H),Real.sqrt_eq_zero_of_nonpos (le_of_not_ge H),Real.sqrt_zero]

private theorem exact_inverse_square_root_load (ε b : ℝ) (B : 0≤b) :
    (∫ v in (0:ℝ)..b,(Real.sqrt (ε-4*v))⁻¹) =
      (Real.sqrt ε-Real.sqrt (ε-4*b))/2 := by
  have E (x : ℝ) : (Real.sqrt x)⁻¹=(max 0 x)^(-1/2:ℝ) := by
    by_cases H : 0≤x
    · rw [max_eq_right H,Real.sqrt_eq_rpow,show (-1/2:ℝ)=-(1/2) by norm_num,Real.rpow_neg H]
    · rw [max_eq_left (le_of_not_ge H),Real.sqrt_eq_zero_of_nonpos (le_of_not_ge H),inv_zero,
        Real.zero_rpow (by norm_num : (-1/2:ℝ)≠0)]
  simp_rw [E]
  rw [cutoff_half_power_load ε b (-1/2) B (by norm_num) (by norm_num),
    show (-1/2:ℝ)+1=1/2 by norm_num,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow,
    ←positive_part_sqrt,←positive_part_sqrt]
  norm_num

private theorem exact_square_root_load (ε b : ℝ) (B : 0≤b) :
    (∫ v in (0:ℝ)..b,Real.sqrt (ε-4*v)) =
      ((max 0 ε)^(3/2:ℝ)-(max 0 (ε-4*b))^(3/2:ℝ))/6 := by
  have E (x : ℝ) : Real.sqrt x=(max 0 x)^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow,←positive_part_sqrt]
  simp_rw [E]
  rw [cutoff_half_power_load ε b (1/2) B (by norm_num) (by norm_num),
    show (1/2:ℝ)+1=3/2 by norm_num]
  norm_num

def commutingDensityElement (s y : ℝ) : ℝ :=
  if 4*y<s then (Real.sqrt (1-4*y/s))⁻¹ else 0

def commutingThreeHalves (s y : ℝ) : ℝ :=
  (s^2/(96*Real.pi))*(max 0 (1-4*y/s))^(3/2:ℝ)

private theorem commuting_density_sqrt (s y : ℝ) (S : 0<s) :
    commutingDensityElement s y=Real.sqrt s*(Real.sqrt (s-4*y))⁻¹ := by
  have e : 1-4*y/s=(s-4*y)/s := by field_simp [S.ne']
  unfold commutingDensityElement
  split_ifs with H
  · rw [e,Real.sqrt_div' _ S.le,inv_div,div_eq_mul_inv]
  · rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 (le_of_not_gt H)),inv_zero,mul_zero]

private theorem commutingDensity_rect_sqrt (s y a b : ℝ) (S : 0<s) (A : 0≤a) (B : 0≤b) :
    (∫ u in (0:ℝ)..a, ∫ v in (0:ℝ)..b, commutingDensityElement s (y+u+v)) =
      (Real.sqrt s/12)*((max 0 (s-4*y))^(3/2:ℝ)+(max 0 (s-4*(y+a+b)))^(3/2:ℝ)-
        (max 0 (s-4*(y+a)))^(3/2:ℝ)-(max 0 (s-4*(y+b)))^(3/2:ℝ)) := by
  let ε := s-4*y
  have eq0 (u v : ℝ) : s-4*(y+u+v)=ε-4*u-4*v := by unfold ε; ring
  simp_rw [commuting_density_sqrt s _ S,eq0,intervalIntegral.integral_const_mul,
    exact_inverse_square_root_load _ b B]
  have E (u : ℝ) : ε-4*u-4*b=(ε-4*b)-4*u := by ring
  simp_rw [E,intervalIntegral.integral_div,
    intervalIntegral.integral_sub ((by fun_prop : Continuous (fun u : ℝ => Real.sqrt (ε-4*u))).intervalIntegrable 0 a)
      ((by fun_prop : Continuous (fun u : ℝ => Real.sqrt ((ε-4*b)-4*u))).intervalIntegrable 0 a),
    exact_square_root_load _ a A]
  have a₀ : ε-4*a=s-4*(y+a) := by unfold ε; ring
  have b₀ : ε-4*b=s-4*(y+b) := by unfold ε; ring
  have ab₀ : ε-4*b-4*a=s-4*(y+a+b) := by unfold ε; ring
  rw [a₀,b₀]
  rw [b₀] at ab₀
  rw [ab₀]
  unfold ε
  ring

private theorem cutoff_three_halves_scale (s y : ℝ) (S : 0<s) :
    Real.sqrt s*(max 0 (s-4*y))^(3/2:ℝ)=s^2*(max 0 (1-4*y/s))^(3/2:ℝ) := by
  have e : s-4*y=s*(1-4*y/s) := by field_simp [S.ne']
  have H : s*max 0 (1-4*y/s)=max 0 (s-4*y) := by
    rw [mul_max_of_nonneg _ _ S.le,mul_zero,←e]
  rw [←H,Real.mul_rpow S.le (le_max_left _ _),
    ←mul_assoc,Real.sqrt_eq_rpow,←Real.rpow_add S,
    show (1/2:ℝ)+3/2=2 by norm_num,Real.rpow_two]

theorem actual_commuting_density_rectangle (s y a b : ℝ) (S : 0<s) (A : 0≤a) (B : 0≤b) :
    (1/(8*Real.pi))*(∫ u in (0:ℝ)..a,∫ v in (0:ℝ)..b,commutingDensityElement s (y+u+v)) =
      commutingThreeHalves s (y+a+b)+commutingThreeHalves s y-
        commutingThreeHalves s (y+a)-commutingThreeHalves s (y+b) := by
  rw [commutingDensity_rect_sqrt s y a b S A B]
  have C (d : ℝ) : (Real.sqrt s/12)*(max 0 (s-4*d))^(3/2:ℝ)=
      (s^2/12)*(max 0 (1-4*d/s))^(3/2:ℝ) := by
    rw [div_mul_eq_mul_div,cutoff_three_halves_scale s d S]; ring
  let V := fun d : ℝ => (max 0 (s-4*d))^(3/2:ℝ)
  have D : (Real.sqrt s/12)*(V y+V (y+a+b)-V (y+a)-V (y+b)) =
      (Real.sqrt s/12)*V y+(Real.sqrt s/12)*V (y+a+b)-(Real.sqrt s/12)*V (y+a)-(Real.sqrt s/12)*V (y+b) := by ring
  have K (d : ℝ) : (Real.sqrt s/12)*V d=(s^2/12)*(max 0 (1-4*d/s))^(3/2:ℝ) := C d
  rw [D]
  simp only [K,commutingThreeHalves]
  ring

variable {ι : Type*} [Fintype ι]

theorem actual_commuting_density_all_levels (m : ι→ℝ) (M s x a b : ℝ)
    (S : 0<s) (A : 0≤a) (B : 0≤b) :
    (M/(8*Real.pi))*∑ i,∫ u in (0:ℝ)..a,∫ v in (0:ℝ)..b,
        commutingDensityElement s (m i+x+u+v) =
      M*∑ i, (commutingThreeHalves s (m i+x+a+b)+commutingThreeHalves s (m i+x)-
        commutingThreeHalves s (m i+x+a)-commutingThreeHalves s (m i+x+b)) := by
  have H (i : ι) := actual_commuting_density_rectangle s (m i+x) a b S A B
  simp_rw [← H]
  rw [←Finset.mul_sum]
  ring

#print axioms actual_commuting_density_rectangle
#print axioms actual_commuting_density_all_levels
end
end SAQG.Full.Dynamics
