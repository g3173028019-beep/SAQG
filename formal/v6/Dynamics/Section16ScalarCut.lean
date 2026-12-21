import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Original §16 scalar square-root threshold: explicit integrable
second primitive across the branch edge. No bounded second derivative
through that edge is assumed. -/
namespace SAQG.Full.Dynamics.Section16ScalarCut
open MeasureTheory Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 950000

def opening (D y : ℝ) := (max (D-y) 0)^((3:ℝ)/2)
def cut (D y : ℝ) := if y<D then (D-y)^(-(1:ℝ)/2) else 0

private theorem intervalIntegrable_shifted_rpow (D a b p : ℝ) (hp : -1<p) :
    IntervalIntegrable (fun y : ℝ=>(D-y)^p) volume a b := by
  have H := intervalIntegral.intervalIntegrable_rpow' (a:=D-a) (b:=D-b) hp
  simpa only [sub_sub_cancel] using H.comp_sub_left D

private theorem cut_primitive_neg (D a b : ℝ) :
    (∫ y in a..b, (D-y)^(-(1:ℝ)/2)) =
      2*(Real.sqrt (D-a)-Real.sqrt (D-b)) := by
  rw [intervalIntegral.integral_comp_sub_left (f:=fun r : ℝ=>r^(-(1:ℝ)/2)) D,
    integral_rpow (Or.inl (by norm_num : -1< -(1:ℝ)/2)),
    show -(1:ℝ)/2+1=1/2 by norm_num,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  ring

private theorem cut_primitive_pos (D a b : ℝ) :
    (∫ y in a..b, (D-y)^((1:ℝ)/2)) =
      (2/3:ℝ)*((D-a)^((3:ℝ)/2)-(D-b)^((3:ℝ)/2)) := by
  rw [intervalIntegral.integral_comp_sub_left (f:=fun r : ℝ=>r^((1:ℝ)/2)) D,
    integral_rpow (Or.inl (by norm_num : -1<(1:ℝ)/2)),show (1:ℝ)/2+1=3/2 by norm_num]
  ring

private theorem cut_under_threshold_integrand (D m y : ℝ) (hy : y≤D) :
    (m-y)*cut D y=(m-D)*(D-y)^(-(1:ℝ)/2)+(D-y)^((1:ℝ)/2) := by
  rcases hy.eq_or_lt with h|h
  · subst y
    simp [cut,Real.zero_rpow (by norm_num : (-(1:ℝ)/2)≠0)]
  · rw [cut,ite_eq_left h]
    have he : (D-y)^((1:ℝ)/2)=(D-y)*(D-y)^(-(1:ℝ)/2) := by
      nth_rw 2 [← Real.rpow_one (D-y)]
      rw [← Real.rpow_add (sub_pos.mpr h)]
      congr 1
      norm_num
    rw [he]
    ring

theorem cut_weighted_core (D d m : ℝ) (hd : d≤m) :
    IntervalIntegrable (fun y : ℝ=>(m-y)*cut D y) volume d m ∧
      opening D m =
        opening D d-(3/2:ℝ)*Real.sqrt (max (D-d) 0)*(m-d)+
          (3/4:ℝ)*(∫ y in d..m, (m-y)*cut D y) := by
  by_cases hdD : D≤d
  · have hZ (y : ℝ) (hy : y∈uIcc d m) : (m-y)*cut D y=0 := by
      rw [uIcc_of_le hd] at hy
      simp [cut,not_lt_of_ge (hdD.trans hy.1)]
    refine ⟨(intervalIntegrable_const (c:=(0:ℝ))).congr_uIoo
      (fun y hy=>(hZ y (uIoo_subset_uIcc_self hy)).symm),?_⟩
    have h0D : ∫ y in d..m, (m-y)*cut D y=0 := by
      rw [intervalIntegral.integral_congr hZ,intervalIntegral.integral_zero]
    rw [h0D]
    simp [opening,max_eq_right (sub_nonpos.mpr hdD),
      max_eq_right (sub_nonpos.mpr (hdD.trans hd)),Real.zero_rpow (by norm_num : (3:ℝ)/2≠0)]
  have hDb : d<D := lt_of_not_ge hdD
  let b := min m D
  have hdb : d≤b := le_min hd hDb.le
  have hbD : b≤D := min_le_right _ _
  have hbm : b≤m := min_le_left _ _
  let v := fun y : ℝ=>(m-y)*cut D y
  have hV1 : ∀ y∈uIcc d b,
      v y=(m-D)*(D-y)^(-(1:ℝ)/2)+(D-y)^((1:ℝ)/2) := by
    intro y hy
    rw [uIcc_of_le hdb] at hy
    exact cut_under_threshold_integrand D m y (hy.2.trans hbD)
  have hI₁ := intervalIntegrable_shifted_rpow D d b (-(1:ℝ)/2) (by norm_num)
  have hI₂ := intervalIntegrable_shifted_rpow D d b ((1:ℝ)/2) (by norm_num)
  have hI : IntervalIntegrable v volume d b :=
    ((hI₁.const_mul (m-D)).add hI₂).congr_uIoo
      (fun y hy=>(hV1 y (uIoo_subset_uIcc_self hy)).symm)
  have hbZ : ∀ y∈uIcc b m, v y=0 := by
    by_cases h : m≤D
    · have hb : b=m := min_eq_left h
      rw [hb]
      intro y hy
      have hy' : y=m := by simpa using hy
      simp [v,hy']
    · have hb : b=D := min_eq_right (le_of_not_ge h)
      intro y hy
      rw [uIcc_of_le hbm,hb] at hy
      simp [v,cut,not_lt_of_ge hy.1]
  have hI' : IntervalIntegrable v volume b m :=
    (intervalIntegrable_const (c:=(0:ℝ))).congr_uIoo
      (fun y hy=>(hbZ y (uIoo_subset_uIcc_self hy)).symm)
  have hZ : (∫ y in b..m, v y)=0 := by
    rw [intervalIntegral.integral_congr hbZ,intervalIntegral.integral_zero]
  have he : (∫ y in d..m, v y)=
      (m-D)*(2*(Real.sqrt (D-d)-Real.sqrt (D-b)))+
      (2/3:ℝ)*((D-d)^((3:ℝ)/2)-(D-b)^((3:ℝ)/2)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hI hI',hZ,add_zero,
      intervalIntegral.integral_congr hV1,intervalIntegral.integral_add (hI₁.const_mul _) hI₂,
      intervalIntegral.integral_const_mul,cut_primitive_neg,cut_primitive_pos]
  refine ⟨hI.trans hI',?_⟩
  change opening D m=opening D d-(3/2:ℝ)*Real.sqrt (max (D-d) 0)*(m-d)+
    (3/4:ℝ)*(∫ y in d..m, v y)
  rw [he]
  have hDr : 0<D-d := sub_pos.mpr hDb
  have hP (r : ℝ) (hr : 0<r) : r^((3:ℝ)/2)=r*Real.sqrt r := by
    rw [Real.sqrt_eq_rpow,show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add hr,Real.rpow_one]
  by_cases h : m<D
  · have hb : b=m := min_eq_left h.le
    have hm : 0<D-m := sub_pos.mpr h
    unfold opening
    rw [hb,max_eq_left hm.le,max_eq_left hDr.le,hP _ hm,hP _ hDr]
    ring
  · have hm : D≤m := le_of_not_gt h
    have hb : b=D := min_eq_right hm
    unfold opening
    rw [hb,max_eq_right (sub_nonpos.mpr hm),max_eq_left hDr.le,sub_self,Real.sqrt_zero,
      Real.zero_rpow (by norm_num : ((3:ℝ)/2)≠0),hP _ hDr]
    ring

theorem cut_weighted_primitive (D d m : ℝ) (hd : d≤m) :
    opening D m =
      opening D d-(3/2:ℝ)*Real.sqrt (max (D-d) 0)*(m-d)+
        (3/4:ℝ)*(∫ y in d..m, (m-y)*cut D y) :=
  (cut_weighted_core D d m hd).2

#print axioms cut_weighted_core
#print axioms cut_weighted_primitive
end
end SAQG.Full.Dynamics.Section16ScalarCut
