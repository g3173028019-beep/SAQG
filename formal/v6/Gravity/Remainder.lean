import Gravity.ContinuumReal
import Mathlib.Analysis.Calculus.Taylor

/-! Quantitative transfer of the first and second cancellations in normal:remainder.
The geometric estimates are stated at the data-jet level (normalized lengths,
affine cancellation, smooth angle differential), before assembling a weak limit.
No assumptions are expressed as the desired residual or summed action convergence. -/
namespace SAQG.Sections.Gravity
open Set

/-- Actual one-dimensional Taylor estimate for the path through normalized
length data. This is applied to the real signed defect along a straight data
segment, not to arbitrary solutions of the field equations. -/
theorem defect_ray_quadratic (d : ℝ → ℝ) (Q : ℝ)
    (smooth : ContDiff ℝ 2 d)
    (bound : ∀ s ∈ Icc (0:ℝ) 1, |iteratedDeriv 2 d s| ≤ Q) :
    |d 1-d 0-iteratedDeriv 1 d 0|≤Q/2 := by
  have hs : ContDiffOn ℝ ((1 : WithTop ℕ∞)+1) d (uIcc 0 1) := by
    convert smooth.contDiffOn (s:=uIcc 0 1) using 1; decide
  obtain ⟨s,hs',h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1)
    (f:=d) (x:=1) (x₀:=0) (by norm_num) hs
  have hu : UniqueDiffOn ℝ (uIcc (0:ℝ) 1) := uniqueDiffOn_uIcc (by norm_num)
  have hd := iteratedDerivWithin_eq_iteratedDeriv (n:=1) hu
    ((smooth.of_le (by norm_num : (1 : WithTop ℕ∞)≤2)).contDiffAt)
    (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 1)
  have hpoly : taylorWithinEval d 1 (uIcc 0 1) 0 1=d 0+iteratedDeriv 1 d 0 := by
    change taylorWithinEval d (0+1) (uIcc 0 1) 0 1=_
    rw [taylorWithinEval_succ,taylor_within_zero_eval,hd]
    norm_num
  rw [hpoly] at h
  norm_num at h
  have hs0 := uIoo_subset_uIcc_self hs'
  rw [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] at hs0
  have hd0 := bound s hs0
  rw [show d 1-d 0-iteratedDeriv 1 d 0=d 1-(d 0+iteratedDeriv 1 d 0) by ring,iteratedDeriv_one,h]
  rw [abs_div]; norm_num
  linarith

/-- Decompose the raw length increment into affine strain, quadratic remainder
and straight-to-geodesic discrepancy. The linearizations at the two
constant reference metrics each annihilate the affine strain. The two
remaining linear penalties scale independently, so one cannot silently
replace the step by presupposing a small nonlinear result. -/
theorem nonlinear_defect_transfer {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (defect : ℝ → ℝ) (a r B G S : ℝ)
    (aPart rem pathErr : V) (L Lflat : V →L[ℝ] ℝ)
    (strict : 0≤a ∧ 0≤r ∧ 0≤B ∧ 0≤G ∧ 0≤S)
    (constantBranch : defect 0=0)
    (fromLengthRay : iteratedDeriv 1 defect 0 = L (aPart+rem+pathErr))
    (affineCancellation : L aPart=0 ∧ Lflat aPart=0)
    (lipschitz : ‖L-Lflat‖≤S*r^2)
    (geo : ‖pathErr‖≤G*a^2*r^2)
    (jetRem : ‖rem‖≤B*a^2)
    (smooth : ContDiff ℝ 2 defect)
    (curvatureRay : ∀ s ∈ Icc (0:ℝ) 1,
      |iteratedDeriv 2 defect s| ≤ B*(a*r)^2) :
    |defect 1-Lflat (aPart+rem)| ≤ (B/2+‖L‖*G+S*B)*a^2*r^2 := by
  obtain ⟨ha,hr,hB,hG,hS⟩ := strict
  have Taylor := defect_ray_quadratic defect (B*(a*r)^2) smooth curvatureRay
  rw [fromLengthRay,constantBranch,sub_zero,map_add,map_add,affineCancellation.1,zero_add] at Taylor
  have pathCost : |L pathErr|≤‖L‖*(G*a^2*r^2) := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left geo (norm_nonneg _))
  have gradCost : |L rem-Lflat rem|≤(S*r^2)*(B*a^2) := by
    change |(L-Lflat) rem| ≤ (S*r^2)*(B*a^2)
    rw [← Real.norm_eq_abs]
    exact ((L-Lflat).le_opNorm _).trans (mul_le_mul lipschitz jetRem (norm_nonneg _)
      (mul_nonneg hS (sq_nonneg r)))
  rw [map_add,affineCancellation.2,zero_add]
  calc
    |defect 1-Lflat rem| =
      |(defect 1-(L rem+L pathErr)) + L pathErr + (L rem-Lflat rem)| := by
        congr 1; ring
    _ ≤ |defect 1-(L rem+L pathErr)|+|L pathErr|+|L rem-Lflat rem| :=
      (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ B*(a*r)^2/2+‖L‖*(G*a^2*r^2)+(S*r^2)*(B*a^2) := by
      exact add_le_add (add_le_add Taylor pathCost) gradCost
    _ = (B/2+‖L‖*G+S*B)*a^2*r^2 := by ring

/-- Multiplication by area gives the quadratic-in-radius quartic-in-mesh
residual required by LocalChartEstimates. Both amplitude variations matter;
the unperturbed defect need not vanish on a general smooth test. -/
theorem weighted_hinge_error (A Aflat ε εlin test a r B G U V W : ℝ)
    (bounds : 0≤a ∧ 0≤r ∧ 0≤B ∧ 0≤G ∧ 0≤U ∧ 0≤V ∧ 0≤W)
    (areaSize : |A|≤U*a^2) (areaChange : |A-Aflat|≤G*a^2*r^2)
    (defectChange : |ε-εlin|≤B*a^2*r^2) (flatDefect : |εlin|≤V*a^2)
    (testBound : |test|≤W) :
    |2*test*(A*ε)-2*test*(Aflat*εlin)|≤ (2*W*(U*B+G*V))*a^4*r^2 := by
  obtain ⟨ha,hr,hB,hG,hU,hV,hW⟩ := bounds
  have one : |A*(ε-εlin)|≤(U*a^2)*(B*a^2*r^2) := by
    rw [abs_mul]
    exact mul_le_mul areaSize defectChange (abs_nonneg _) (mul_nonneg hU (sq_nonneg a))
  have two : |(A-Aflat)*εlin|≤(G*a^2*r^2)*(V*a^2) := by
    rw [abs_mul]
    exact mul_le_mul areaChange flatDefect (abs_nonneg _)
      (mul_nonneg (mul_nonneg hG (sq_nonneg a)) (sq_nonneg r))
  have three : |A*(ε-εlin)+(A-Aflat)*εlin|≤(U*a^2)*(B*a^2*r^2)+(G*a^2*r^2)*(V*a^2) :=
    (abs_add_le _ _).trans (add_le_add one two)
  calc
    |2*test*(A*ε)-2*test*(Aflat*εlin)| = 2*|test| * |A*(ε-εlin)+(A-Aflat)*εlin| := by
      rw [show 2*test*(A*ε)-2*test*(Aflat*εlin)=2*test*(A*(ε-εlin)+(A-Aflat)*εlin) by ring]
      simp [abs_mul]
    _ ≤ (2*W)*((U*a^2)*(B*a^2*r^2)+(G*a^2*r^2)*(V*a^2)) :=
      mul_le_mul (by linarith) three (abs_nonneg _) (by linarith)
    _ = (2*W*(U*B+G*V))*a^4*r^2 := by ring
end SAQG.Sections.Gravity
