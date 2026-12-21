import Foundation.Microgeometry
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-! SAQG main.tex 382–402. Flat-sheet additive comparison, not the
loaded determinant action. The actual induced metric of a straight
normal displacement changes in the rank-one direction of its two
slope components. The C² coefficient below is obtained by differentiating
tension plus the ordinary compact kinetic density on that metric. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
open Filter
open scoped Topology
namespace SAQG.Foundation

noncomputable def additiveStress (T a b : ℝ) : Sym2 ℝ :=
  ⟨T+a+b,a-b,-T+a+b⟩

theorem additiveStress_det (T a b : ℝ) :
    (additiveStress T a b).det = 4*a*b-T^2 := by
  unfold additiveStress Sym2.det
  ring

noncomputable def normalRankOneMetric (z : ℝ) (r : PlaneVector ℝ) : Sym2 ℝ :=
  ⟨-1+z*r.u^2,z*r.u*r.v,1+z*r.v^2⟩

theorem normalRankOneMetric_det (z : ℝ) (r : PlaneVector ℝ) :
    (normalRankOneMetric z r).det = -(1+z*(r.v^2-r.u^2)) := by
  unfold normalRankOneMetric Sym2.det
  ring

theorem normalRankOneMetric_regular_near_zero (r : PlaneVector ℝ) :
    ∀ᶠ z in 𝓝 (0:ℝ), (normalRankOneMetric z r).det < 0 := by
  have hc : Continuous (fun z : ℝ => (normalRankOneMetric z r).det) := by
    simp_rw [normalRankOneMetric_det]
    fun_prop
  apply (isOpen_lt hc continuous_const).mem_nhds
  simp [normalRankOneMetric_det]

/-- Lower-index stress from the two actual conformal null streams:
the Minkowski metric reverses the mixed sign. -/
noncomputable def additiveLowerCurrentGram (a b : ℝ) : Sym2 ℝ :=
  ⟨a+b,b-a,a+b⟩

noncomputable def additiveCompactCofactor (q c : Sym2 ℝ) : ℝ :=
  q.ss*c.tt - 2*q.ts*c.ts + q.tt*c.ss

/-- The ordinary additive tension plus compact kinetic induced-sheet
density. The cofactor contraction divided by det q is exactly q⁻¹:C
on the regular branch; it is not the loaded-area choice. -/
noncomputable def additiveFlatDensity (T a b z : ℝ) (r : PlaneVector ℝ) : ℝ :=
  let q := normalRankOneMetric z r
  let ρ := Real.sqrt (-q.det)
  (-T)*ρ - (1/2:ℝ)*(ρ*(additiveCompactCofactor q (additiveLowerCurrentGram a b)/q.det))

noncomputable def additiveCompactPrincipal (a b : ℝ) (r : PlaneVector ℝ) : ℝ :=
  (a+b)*(r.u^2+r.v^2)+2*(a-b)*r.u*r.v

theorem additiveCompactCofactor_rankOne (a b z : ℝ) (r : PlaneVector ℝ) :
    additiveCompactCofactor (normalRankOneMetric z r) (additiveLowerCurrentGram a b) =
      z*additiveCompactPrincipal a b r := by
  unfold additiveCompactCofactor normalRankOneMetric additiveLowerCurrentGram additiveCompactPrincipal
  ring

/-- The coefficient of the squared normal-amplitude jet. The physically
regular perturbed determinant stays negative near z=0 by continuity. -/
theorem additiveFlatDensity_normal_jet (T a b : ℝ) (r : PlaneVector ℝ) :
    HasDerivAt (fun z => additiveFlatDensity T a b z r)
      ((additiveStress T a b).eval r/2) 0 := by
  let d : ℝ := r.v^2-r.u^2
  let C : ℝ := additiveCompactPrincipal a b r
  let D (z : ℝ) := 1+z*d
  have hD : HasDerivAt D d 0 := by
    have hz : HasDerivAt (fun z : ℝ => z*d) d 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).mul_const d
    exact (hasDerivAt_const_add_iff (1:ℝ)).2 hz
  have hD₀ : D 0 = 1 := by simp [D]
  have hS : HasDerivAt (fun z => Real.sqrt (D z)) ((1/2:ℝ)*d) 0 := by
    have hDne : D 0 ≠ 0 := by rw [hD₀]; norm_num
    simpa only [Function.comp_def,hD₀,Real.sqrt_one,mul_one] using (Real.hasDerivAt_sqrt hDne).comp 0 hD
  have hN : HasDerivAt (fun z : ℝ => z*C) C 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const C
  have hNeg : HasDerivAt (fun z => -D z) (-d) 0 := HasDerivAt.neg hD
  have hRat : HasDerivAt (fun z => (z*C)/(-D z)) (-C) 0 := by
    simpa [hD₀] using HasDerivAt.fun_div hN hNeg (show -D 0 ≠ 0 by rw [hD₀]; norm_num)
  have hCmp : HasDerivAt (fun z => (1/2:ℝ)*(Real.sqrt (D z)*((z*C)/(-D z))))
      ((1/2:ℝ)*(-C)) 0 := by
    simpa [hD₀,Pi.mul_apply] using HasDerivAt.const_mul (1/2:ℝ) (HasDerivAt.mul hS hRat)
  have hf : (fun z => additiveFlatDensity T a b z r) =
      (fun z => (-T)*Real.sqrt (D z)-(1/2:ℝ)*(Real.sqrt (D z)*((z*C)/(-D z)))) := by
    funext z
    simp only [additiveFlatDensity,normalRankOneMetric_det,neg_neg,additiveCompactCofactor_rankOne,D,d,C]
  have hc : (additiveStress T a b).eval r/2 = (-T)*((1/2:ℝ)*d)-(1/2:ℝ)*(-C) := by
    simp only [additiveStress,Sym2.eval,d,C,additiveCompactPrincipal]
    ring
  rw [hf,hc]
  exact HasDerivAt.sub (HasDerivAt.const_mul (-T) hS) hCmp

theorem additiveFlatDensity_potential_same_normal_jet (T a b : ℝ)
    (r : PlaneVector ℝ) (V : ℝ → ℝ) (y : ℝ) :
    HasDerivAt (fun z => additiveFlatDensity T a b z r + V y)
      ((additiveStress T a b).eval r/2) 0 :=
  (additiveFlatDensity_normal_jet T a b r).add_const (V y)

theorem additiveStress_square_completion (T a b : ℝ) (r : PlaneVector ℝ) :
    (additiveStress T a b).tt*(additiveStress T a b).eval r =
      ((additiveStress T a b).tt*r.u+(additiveStress T a b).ts*r.v)^2 +
        (4*a*b-T^2)*r.v^2 := by
  unfold additiveStress Sym2.eval
  ring

/-- Positive definiteness of the exact normal principal symbol is
equivalent to the manuscript's strict ellipticity threshold. -/
theorem additiveStress_elliptic_iff (T a b : ℝ)
    (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∀ r : PlaneVector ℝ, r.u ≠ 0 ∨ r.v ≠ 0 → 0 < (additiveStress T a b).eval r) ↔
      T^2 < 4*a*b := by
  let S := additiveStress T a b
  have hA : 0 < S.tt := by
    change 0 < T+a+b
    linarith
  constructor
  · intro he
    let r : PlaneVector ℝ := ⟨-S.ts/S.tt,1⟩
    have hP : 0 < S.eval r := he r (Or.inr (by norm_num [r]))
    have hq := additiveStress_square_completion T a b r
    change S.tt*S.eval r = (S.tt*r.u+S.ts*r.v)^2 + (4*a*b-T^2)*r.v^2 at hq
    have hz : S.tt*r.u+S.ts*r.v = 0 := by
      change S.tt*(-S.ts/S.tt)+S.ts*1 = 0
      field_simp [hA.ne'] <;> ring
    rw [hz] at hq
    norm_num [r] at hq
    have hp := mul_pos hA hP
    linarith
  · intro hd r hr
    have hD : 0 < 4*a*b-T^2 := sub_pos.mpr hd
    have hq := additiveStress_square_completion T a b r
    change S.tt*S.eval r = (S.tt*r.u+S.ts*r.v)^2+(4*a*b-T^2)*r.v^2 at hq
    have hp : 0 < (S.tt*r.u+S.ts*r.v)^2+(4*a*b-T^2)*r.v^2 := by
      by_cases hv : r.v = 0
      · have hu := hr.resolve_right (not_not.mpr hv)
        rw [hv,mul_zero,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero hA.ne' hu)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hD (sq_pos_of_ne_zero hv))
    change 0 < S.eval r
    have hm : 0 < S.tt*S.eval r := by rw [hq]; exact hp
    exact pos_of_mul_pos_right hm hA.le

#print axioms additiveFlatDensity_normal_jet
#print axioms additiveStress_elliptic_iff

end SAQG.Foundation
