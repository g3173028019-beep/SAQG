import Dynamics.PressureLineMoments

/-! §25 share:weights, aligned physical line response in the real
five-dimensional traceless strain normalization. This is the actual
unit-tangent contraction; no isotropic average is applied to it. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace SAQG.Full.Dynamics.PressureLineMoments

/-- The five normalized strain readings nᵀe_A n/2, with the pair
e₀=diag(1,−1,0) and e₁=diag(1,1,−2)/√3 and three symmetric off-diagonals. -/
def strainRay (x y z : ℝ) : Fin 5 → ℝ :=
  ![(x^2-y^2)/2, (x^2+y^2-2*z^2)/(2*Real.sqrt 3), x*y, x*z, y*z]

def polarizationDot (u v : Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 5, u i * v i

theorem real_strain_ray_normSq (x y z : ℝ) :
    polarizationDot (strainRay x y z) (strainRay x y z) =
      (x^2+y^2+z^2)^2/3 := by
  have h : 0 < Real.sqrt (3:ℝ) := by positivity
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  unfold polarizationDot strainRay
  simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.cons_val_fin_one,Fin.sum_univ_zero,add_zero]
  field_simp [h.ne']
  <;> nlinarith [h2,congrArg (fun t : ℝ => t*(x^2+y^2+z^2)^2) h2,
    congrArg (fun t : ℝ => t*(x^2-y^2)^2) h2,
    congrArg (fun t : ℝ => t*(x*y)^2) h2,
    congrArg (fun t : ℝ => t*(x*z)^2) h2,
    congrArg (fun t : ℝ => t*(y*z)^2) h2,
    congrArg (fun t : ℝ => t*(x^2+y^2-2*z^2)^2) h2]

/-- The genuine rank-one aligned weighting W, with density and inward
pressure moment factored out as one measured nonnegative scalar. -/
def alignedPressureReadout (ρ : ℝ) (n h : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i => ρ*polarizationDot n h*n i

theorem aligned_response_on_its_axis (ρ x y z : ℝ) (hn : x^2+y^2+z^2=1) :
    alignedPressureReadout ρ (strainRay x y z) (strainRay x y z) =
      fun i => (ρ/3)*strainRay x y z i := by
  funext i
  unfold alignedPressureReadout
  rw [real_strain_ray_normSq,hn]
  ring

theorem aligned_response_vanishes_perpendicular (ρ : ℝ) (n h : Fin 5 → ℝ)
    (hh : polarizationDot n h = 0) :
    alignedPressureReadout ρ n h = 0 := by
  funext i
  simp [alignedPressureReadout,hh]

theorem aligned_response_no_other_nonzero_eigenvalue (ρ x y z ev : ℝ)
    (u : Fin 5 → ℝ) (hn : x^2+y^2+z^2=1) (hu : u ≠ 0) (hev : ev ≠ 0)
    (he : alignedPressureReadout ρ (strainRay x y z) u = fun i => ev*u i) :
    ev = ρ/3 := by
  let n := strainRay x y z
  have hg : ∀ i, ρ*polarizationDot n u*n i=ev*u i := congrFun he
  have hNu : polarizationDot n u ≠ 0 := by
    intro hz0
    apply hu
    funext i
    have H := hg i
    simp only [hz0,mul_zero,zero_mul,zero_eq_mul,hev,false_or] at H
    exact H
  have H := congrArg (polarizationDot n) he
  have scale (c : ℝ) (v : Fin 5 → ℝ) :
      polarizationDot n (fun i => c*v i) = c*polarizationDot n v := by
    unfold polarizationDot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change polarizationDot n (fun i => (ρ*polarizationDot n u)*n i) =
    polarizationDot n (fun i => ev*u i) at H
  rw [scale,scale,show polarizationDot n n = 1/3 by
    unfold n; rw [real_strain_ray_normSq,hn]; norm_num] at H
  have H' : (ρ/3)*polarizationDot n u = ev*polarizationDot n u := by linarith
  exact (mul_right_cancel₀ hNu H').symm

#print axioms real_strain_ray_normSq
#print axioms aligned_response_on_its_axis
#print axioms aligned_response_no_other_nonzero_eigenvalue
end SAQG.Full.Dynamics.PressureLineMoments
