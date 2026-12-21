import Gravity.IntrinsicKuhnAngle

/-! An explicit shared two-dimensional Gram pivot. No Lorentz chart or
normal-coordinate matching is postulated in the identities below: given two
linearly independent spacelike ray pivots in the normal quotient, these are
the calculated coordinates of their combinations. -/
namespace SAQG.Sections.Gravity.IntrinsicKuhnAngle
open SignedGramAngle AffineStar FlatDevelopedJet
open scoped BigOperators
noncomputable section

def pivotVec (r s q x y : ℝ) : NVec ℝ :=
  ⟨y*Real.sqrt (gramDiscriminant r s q/r), x*Real.sqrt r+y*q/Real.sqrt r⟩

theorem pivotVec_gram (r s q x y x' y' : ℝ) (hr : 0<r)
    (hd : 0<gramDiscriminant r s q) :
    eta (pivotVec r s q x y) (pivotVec r s q x' y') =
      x*x'*r+(x*y'+y*x')*q+y*y'*s := by
  have hnr : Real.sqrt r≠0 := (Real.sqrt_pos.2 hr).ne'
  have hr2 := Real.sq_sqrt hr.le
  have hd2 := Real.sq_sqrt (div_nonneg hd.le hr.le)
  calc
    _ = x*x'*(Real.sqrt r)^2+(x*y'+y*x')*q+
        y*y'*(q^2/(Real.sqrt r)^2-(Real.sqrt (gramDiscriminant r s q/r))^2) := by
      unfold pivotVec eta
      dsimp only
      field_simp
      <;> ring
    _ = _ := by
      rw [hr2,hd2]
      unfold gramDiscriminant
      field_simp
      <;> ring

theorem pivotVec_orientation (r s q x y x' y' : ℝ) (hr : 0<r) :
    orientedArea (pivotVec r s q x y) (pivotVec r s q x' y') =
      (x*y'-y*x')*Real.sqrt r*Real.sqrt (gramDiscriminant r s q/r) := by
  have hnr : Real.sqrt r≠0 := (Real.sqrt_pos.2 hr).ne'
  unfold orientedArea pivotVec
  dsimp only
  field_simp
  <;> ring

/-- Each step of an oriented cycle can be constructed solely from the three
 Gram entries in a common pivot. The strict positive root is attached to
 the sign of the actual frame, rather than chosen to force cancellation. -/
theorem pivot_cycle_matches_intrinsic (r s q : ℝ) (x y : Fin 4 → ℝ)
    (hr : 0<r) (hd : 0<gramDiscriminant r s q)
    (hspace : ∀ i, 0<x i*x i*r+(x i*y i+y i*x i)*q+y i*y i*s)
    (hrot : ∀ i, 0≤x i*y (i+1)-y i*x (i+1)) :
    ∑ i : Fin 4,
      signedAngle true
        (x i*x i*r+(x i*y i+y i*x i)*q+y i*y i*s)
        (x (i+1)*x (i+1)*r+(x (i+1)*y (i+1)+y (i+1)*x (i+1))*q+y (i+1)*y (i+1)*s)
        (x i*x (i+1)*r+(x i*y (i+1)+y i*x (i+1))*q+y i*y (i+1)*s) = 0 := by
  let v := fun i => pivotVec r s q (x i) (y i)
  have hv : ∀ i, 0<eta (v i) (v i) := by
    intro i
    rw [show eta (v i) (v i) = _ from pivotVec_gram r s q _ _ _ _ hr hd]
    exact hspace i
  have ho : ∀ i, if true then 0≤orientedArea (v i) (v (i+1))
        else orientedArea (v i) (v (i+1))≤0 := by
    intro i
    change 0≤orientedArea (v i) (v (i+1))
    rw [show orientedArea (v i) (v (i+1)) = _ from pivotVec_orientation r s q _ _ _ _ hr]
    exact mul_nonneg (mul_nonneg (hrot _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hh := intrinsic_four_ray_cycle v (fun _ => true) hv ho
  simp only [v, pivotVec_gram _ _ _ _ _ _ _ hr hd] at hh
  exact hh

private theorem ref_spoke (c : Bool×Bool) (j k : Fin 5) :
    spokeGram referenceLengths c j k=lorentz (vertex c j.val) (vertex c k.val) := by
  rw [← moved_zero (0:LinearStrain),spokeGram_moved]
  simp [moved]

/-- At the actual reference Kuhn hinge the four rays are X,Y,−X,−Y
in cyclic order in their common Gram pivot. Therefore the *computed
intrinsic formula* has zero defect at the reference length array. -/
theorem reference_intrinsic_defect_zero : defect referenceLengths = 0 := by
  let x : Fin 4 → ℝ := ![1,0,-1,0]
  let y : Fin 4 → ℝ := ![0,1,0,-1]
  let r := wedgeR referenceLengths 0
  let s := wedgeS referenceLengths 0
  let q := wedgeQ referenceLengths 0
  have hr : 0<r := (reference_strict 0).2.1
  have hs : 0<s := (reference_strict 0).2.2.1
  have hd : 0<gramDiscriminant r s q := (reference_strict 0).2.2.2
  have hp : ∀ i, 0<x i*x i*r+(x i*y i+y i*x i)*q+y i*y i*s := by
    intro i
    fin_cases i <;> first
      | simpa [x,y] using hr
      | simpa [x,y] using hs
  have ho : ∀ i, 0≤x i*y (i+1)-y i*x (i+1) := by
    intro i
    fin_cases i <;> norm_num [x,y]
  have hr' (i : Fin 4) :
      wedgeR referenceLengths i=x i*x i*r+(x i*y i+y i*x i)*q+y i*y i*s := by
    fin_cases i <;> norm_num [x,y,r,s,q,wedgeR,wedgeS,wedgeQ,incomingIndex,
      commonRayIndex,cycleCell,normalGram,reference_hingePivot,ref_spoke,vertex,order,lorentz,d4,tilt]
  have hs' (i : Fin 4) :
      wedgeS referenceLengths i=
        x (i+1)*x (i+1)*r+(x (i+1)*y (i+1)+y (i+1)*x (i+1))*q+y (i+1)*y (i+1)*s := by
    fin_cases i <;> norm_num [x,y,r,s,q,wedgeR,wedgeS,wedgeQ,incomingIndex,
      commonRayIndex,cycleCell,normalGram,reference_hingePivot,ref_spoke,vertex,order,lorentz,d4,tilt]
  have hq' (i : Fin 4) :
      wedgeQ referenceLengths i=
        x i*x (i+1)*r+(x i*y (i+1)+y i*x (i+1))*q+y i*y (i+1)*s := by
    fin_cases i <;> norm_num [x,y,r,s,q,wedgeR,wedgeS,wedgeQ,incomingIndex,
      commonRayIndex,cycleCell,normalGram,reference_hingePivot,ref_spoke,vertex,order,lorentz,d4,tilt]
  unfold defect
  simp only [hr',hs',hq']
  rw [pivot_cycle_matches_intrinsic r s q x y hr hd hp ho,neg_zero]

end
end SAQG.Sections.Gravity.IntrinsicKuhnAngle
