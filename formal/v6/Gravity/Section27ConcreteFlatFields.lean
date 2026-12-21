import Gravity.Section27ConcreteCapFields

/-! The physical flat exterior of the resolved §27 screen in the original
Cartesian sheet coordinates. Both the transverse metric and its inverse
are the Kronecker tensor, not a second metric on the same specimen. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace SAQG.Full.Gravity.ProductScreen

def concreteFlatH (i j : SIndices) : ℝ := if i=j then 1 else 0

private theorem flat_h_sym (i j : SIndices) : concreteFlatH i j=concreteFlatH j i := by
  by_cases h : i=j
  · simp [concreteFlatH,h]
  · simp [concreteFlatH,h,Ne.symm h]

private theorem flat_h_inverse (i j : SIndices) :
    ∑ k,concreteFlatH i k*concreteFlatH k j=if i=j then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · simp [concreteFlatH]
  · intro k _ hk
    simp [concreteFlatH,Ne.symm hk]
  · simp

def actualConcreteFlatFields
    (A : ℝ→ℝ) (hA : ∀ u,0<A u) (hsA : ContDiff ℝ 2 A)
    (H : ℝ→(ℝ×ℝ)→ℝ) (hsH : ContDiff ℝ 2 (fun q : ℝ×(ℝ×ℝ)=>H q.1 q.2)) :
    Fields where
  A := A
  A_pos := hA
  A_smooth := hsA
  H := H
  h := fun _=>concreteFlatH
  hi := fun _=>concreteFlatH
  h_sym := fun _=>flat_h_sym
  hi_sym := fun _=>flat_h_sym
  inv_right := fun _=>flat_h_inverse
  h_smooth := fun _ _ _ _=>contDiff_const
  hi_smooth := fun _ _ _ _=>contDiff_const
  H_smooth := actual_height_C2_follows_from_joint_chart H hsH

/-- The actual second Cartesian derivatives at a fixed axial time. -/
def cartesianQuietLaplacian (H : ℝ→(ℝ×ℝ)→ℝ) (p : Point) : ℝ :=
  s2 (fun i=>partialScreen (fun x=>partialScreen (H p.u) x i) p.xy i)

section
variable (A : ℝ→ℝ) (hA : ∀ u,0<A u) (hsA : ContDiff ℝ 2 A)
  (H : ℝ→(ℝ×ℝ)→ℝ) (hsH : ContDiff ℝ 2 (fun q : ℝ×(ℝ×ℝ)=>H q.1 q.2))

local notation "D" => actualConcreteFlatFields A hA hsA H hsH

private theorem flat_dh_zero (p : Point) (d i j : SIndices) : dh D p d i j=0 := by
  change deriv (fun _ : ℝ=>concreteFlatH i j) 0=0
  simp

private theorem flat_connection_zero (p : Point) (k i j : SIndices) :
    gammaBar D p k i j=0 := by
  simp [gammaBar,s2,flat_dh_zero]

private theorem flat_screen_ricci_zero (p : Point) (i j : SIndices) :
    screenRicci D p i j=0 := by
  simp [screenRicci,s2,flat_connection_zero,coordDeriv_const]

theorem actual_flat_exterior_quiet_gaussian_zero (p : Point) :
    quietGaussian D p=0 := by
  simp [quietGaussian,quietScalar,s2,flat_screen_ricci_zero]

theorem actual_flat_exterior_area_density_one (p : Point) :
    areaDensity D p=1 := by
  change Real.sqrt (concreteFlatH 0 0*concreteFlatH 1 1-
    concreteFlatH 0 1*concreteFlatH 1 0)=1
  norm_num [concreteFlatH,Fin.ext_iff]

private theorem flat_shift_fixed_time (p : Point) (i : SIndices) (t : ℝ) :
    (shift p (liftIndex i) t).u=p.u := by
  fin_cases i <;> simp [shift,liftIndex,Fin.ext_iff]

private theorem flat_shift_native_coordinate (p : Point) (i : SIndices) (t : ℝ) :
    (shift p (liftIndex i) t).xy=shiftScreen p.xy i t := by
  fin_cases i <;> simp [shift,liftIndex,shiftScreen,Point.xy,Fin.ext_iff]

private theorem flat_native_gradient (p : Point) (i : SIndices) :
    gradH D p i=partialScreen (H p.u) p.xy i := by
  have hl (j : SIndices) : dH D p (liftIndex j)=partialScreen (H p.u) p.xy j :=
    actual_height_partial_along_screen D p j
  fin_cases i
  · change concreteFlatH 0 0*dH D p (liftIndex 0)+
      concreteFlatH 0 1*dH D p (liftIndex 1)=_
    simp [concreteFlatH,hl]
  · change concreteFlatH 1 0*dH D p (liftIndex 0)+
      concreteFlatH 1 1*dH D p (liftIndex 1)=_
    simp [concreteFlatH,hl]

theorem actual_flat_exterior_height_laplacian (p : Point) :
    screenLaplacian D p=cartesianQuietLaplacian H p := by
  simp [screenLaplacian,cartesianQuietLaplacian,s2,flat_connection_zero,flat_native_gradient,
    coordDeriv,partialScreen,flat_shift_fixed_time,flat_shift_native_coordinate]

theorem actual_flat_exterior_complete_tensor_equivalence
    (F : ℝ) (P : Point→ℝ) (p : Point) :
    (∀ i j,fieldEquation D F (fun _=>0) P p i j) ↔
      -4*F*A p.u*deriv (deriv A) p.u-F*cartesianQuietLaplacian H p=P p := by
  have hz := actual_flat_exterior_quiet_gaussian_zero A hA hsA H hsH p
  have h :=
    actual_complete_local_tensor_reduction D F (fun _=>0) P p
      (by rw [hz,mul_zero])
      (fun i j=>by rw [flat_screen_ricci_zero,hz,zero_mul])
  rw [actual_flat_exterior_height_laplacian] at h
  exact h
end

#print axioms actual_flat_exterior_quiet_gaussian_zero
#print axioms actual_flat_exterior_area_density_one
#print axioms actual_flat_exterior_height_laplacian
#print axioms actual_flat_exterior_complete_tensor_equivalence
end SAQG.Full.Gravity.ProductScreen
