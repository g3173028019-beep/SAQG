import Causal.CutConstraintCore
import Causal.ActualAllHeightInterior

/-! The actual common developed-flat tangent underlying TeX 3644–3648.
One normal displacement of a registered shell pole leaves all shell
edge squares fixed to first order and creates the same Q at arbitrary
heights. There is an explicit covector realization of each independent
cut tip displacement in the very same nonsymmetric Lorentz metric.
Stationarity of *every* middle equation after angular regrouping is
separate from this existence result. -/
namespace SAQG.Causal.FacetTransport
noncomputable section
set_option maxHeartbeats 450000
abbrev FlatWardVector := ℝ × ℝ × ℝ × ℝ

def flatWardNormal : FlatWardVector :=
  (299451001/5998,3992720/2999,4990900/2999,4491810/2999)

theorem actual_flat_ward_normal_shell (i : Link) :
    referenceMetric (actualShellVector i) flatWardNormal=0 := by
  cases i <;> norm_num [actualShellVector,obliqueReferencePoint,flatWardNormal,
    referenceMetric,referenceAlpha,obliqueEuclidean,referenceTiltForm]

theorem actual_flat_ward_normal_height :
    referenceMetric heightTangent flatWardNormal=-(1:ℝ)/2 := by
  norm_num [heightTangent,flatWardNormal,referenceMetric,referenceAlpha,obliqueEuclidean,referenceTiltForm]

def flatWardAmbientRead (v : FlatWardVector) : DisplacementCovector ℝ :=
  ⟨referenceMetric heightTangent v, referenceMetric (actualShellVector .E₁) v,
    referenceMetric (actualShellVector .E₂) v, referenceMetric (actualShellVector .U) v⟩

def flatWardLiftCovector (z : DisplacementCovector ℝ) : FlatWardVector :=
  let v : FlatWardVector := (z.t,(4*z.e₁+2*z.e₂)/3,(2*z.e₁+4*z.e₂)/3,z.polar)
  let w : FlatWardVector := (100,8/3,10/3,3)
  v + ((referenceAlpha ℝ)*referenceTiltForm v/(-(2999:ℝ)/300000000)) • w

theorem actual_flat_ward_every_tip_covector (z : DisplacementCovector ℝ) :
    flatWardAmbientRead (flatWardLiftCovector z)=z := by
  cases z
  simp [flatWardAmbientRead,flatWardLiftCovector,actualShellVector,heightTangent,obliqueReferencePoint,
    referenceMetric,referenceAlpha,obliqueEuclidean,referenceTiltForm,smul_eq_mul]
  constructor
  · ring
  · constructor
    · ring
    · constructor <;> ring

private theorem ward_metric_symm (v w : FlatWardVector) :
    referenceMetric v w=referenceMetric w v := by
  unfold referenceMetric obliqueEuclidean
  ring

private theorem ward_metric_sub_right (v x y : FlatWardVector) :
    referenceMetric v (x-y)=referenceMetric v x-referenceMetric v y := by
  unfold referenceMetric obliqueEuclidean referenceTiltForm
  simp only [Prod.fst_sub,Prod.snd_sub]
  ring

private theorem ward_metric_sub_left (v x y : FlatWardVector) :
    referenceMetric (x-y) v=referenceMetric x v-referenceMetric y v := by
  rw [ward_metric_symm (x-y) v,ward_metric_sub_right,ward_metric_symm v x,ward_metric_symm v y]

private theorem ward_metric_smul_left (q : ℝ) (v w : FlatWardVector) :
    referenceMetric (q•v) w=q*referenceMetric v w := by
  unfold referenceMetric obliqueEuclidean referenceTiltForm
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private theorem ward_metric_smul_right (q : ℝ) (v w : FlatWardVector) :
    referenceMetric v (q•w)=q*referenceMetric v w := by
  rw [ward_metric_symm v (q•w),ward_metric_smul_left,ward_metric_symm w v]

private theorem ward_metric_quadratic_path (v d : FlatWardVector) :
    HasDerivAt (fun t : ℝ => referenceMetric (v+t•d) (v+t•d)) (2*referenceMetric v d) 0 := by
  have P (t : ℝ) : referenceMetric (v+t•d) (v+t•d)=
      referenceMetric v v+2*referenceMetric v d*t+referenceMetric d d*t^2 := by
    unfold referenceMetric obliqueEuclidean referenceTiltForm
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  simp_rw [P]
  have E : (fun t : ℝ => referenceMetric v v+2*referenceMetric v d*t+referenceMetric d d*t^2) =
      (fun t : ℝ => referenceMetric v v+2*referenceMetric v d*t)+(fun t : ℝ => referenceMetric d d*t^2) := rfl
  rw [E]
  simpa using (((hasDerivAt_id (0:ℝ)).const_mul (2*referenceMetric v d)).const_add
    (referenceMetric v v)).add (((hasDerivAt_id (0:ℝ)).pow 2).const_mul (referenceMetric d d))

def flatWardSquaredEdge (v w : FlatWardVector) : ℝ :=
    referenceMetric (v-w) (v-w)

private theorem flatWardSquaredEdge_jet (v w d e : FlatWardVector) :
    HasDerivAt (fun t : ℝ => flatWardSquaredEdge (v+t•d) (w+t•e))
      (2*referenceMetric (v-w) (d-e)) 0 := by
  have P (t : ℝ) : (v+t•d)-(w+t•e)=(v-w)+t•(d-e) := by
    rw [smul_sub]
    abel
  simp_rw [flatWardSquaredEdge,P]
  exact ward_metric_quadratic_path (v-w) (d-e)

def flatWardShellVelocity (q : ℝ) (i : Link) : FlatWardVector :=
  if i=Link.U then q•flatWardNormal else 0

def flatWardShell (q t : ℝ) (i : Link) : FlatWardVector :=
  actualShellVector i+t•flatWardShellVelocity q i

def flatWardTip (p : ℝ) (z : TipDirections) (t : ℝ) : FlatWardVector :=
  p•heightTangent+t•flatWardLiftCovector (cutTipCovector z)

theorem actual_flat_ward_shell_lengths_stationary (q : ℝ) (i j : Link) :
    HasDerivAt (fun t => flatWardSquaredEdge (flatWardShell q t i) (flatWardShell q t j)) 0 0 := by
  have Z (k l : Link) : referenceMetric (actualShellVector k) (flatWardShellVelocity q l)=0 := by
    unfold flatWardShellVelocity
    split
    · rw [ward_metric_smul_right,actual_flat_ward_normal_shell,mul_zero]
    · simp [referenceMetric,obliqueEuclidean,referenceTiltForm]
  have H := flatWardSquaredEdge_jet (actualShellVector i) (actualShellVector j)
    (flatWardShellVelocity q i) (flatWardShellVelocity q j)
  unfold flatWardShell
  simpa only [ward_metric_sub_right,ward_metric_sub_left,Z,sub_zero,mul_zero] using H

theorem actual_flat_ward_leg_jet (p q : ℝ) (z : TipDirections) (i : Link) :
    HasDerivAt (fun t => flatWardSquaredEdge (flatWardTip p z t) (flatWardShell q t i))
      (tipDifferential p (cutTipCovector z) i + if i=Link.U then p*q else 0) 0 := by
  let v := flatWardLiftCovector (cutTipCovector z)
  have H := flatWardSquaredEdge_jet (p•heightTangent) (actualShellVector i) v (flatWardShellVelocity q i)
  have Z : referenceMetric (p•heightTangent-actualShellVector i) (flatWardShellVelocity q i) =
      if i=Link.U then -(p*q)/2 else 0 := by
    unfold flatWardShellVelocity
    split
    · rw [ward_metric_smul_right,ward_metric_sub_left,ward_metric_smul_left,
        actual_flat_ward_normal_height,actual_flat_ward_normal_shell]
      ring
    · simp [referenceMetric,obliqueEuclidean,referenceTiltForm]
  have J : 2*referenceMetric (p•heightTangent-actualShellVector i) v=
      tipDifferential p (cutTipCovector z) i := by
    rw [ward_metric_sub_left,ward_metric_smul_left,← actual_flat_ward_every_tip_covector (cutTipCovector z)]
    change _ = tipDifferential p (flatWardAmbientRead v) i
    cases i <;> unfold flatWardAmbientRead tipDifferential <;>
      simp [heightTangent,actualShellVector,obliqueReferencePoint,referenceMetric,obliqueEuclidean,
        referenceTiltForm] <;> ring
  have E : 2*referenceMetric (p•heightTangent-actualShellVector i) (v-flatWardShellVelocity q i) =
      tipDifferential p (cutTipCovector z) i + if i=Link.U then p*q else 0 := by
    rw [ward_metric_sub_right,mul_sub,J,Z]
    split <;> ring
  rw [E] at H
  exact H

theorem actual_flat_ward_same_Q (p q : ℝ) (P : p≠0) (z : TipDirections) :
    physicalQ p (fun i => deriv (fun t => flatWardSquaredEdge (flatWardTip p z t) (flatWardShell q t i)) 0)=q := by
  have E : (fun i => deriv (fun t => flatWardSquaredEdge (flatWardTip p z t) (flatWardShell q t i)) 0)=
      fun i => tipDifferential p (cutTipCovector z) i + if i=Link.U then p*q else 0 :=
    funext (fun i => (actual_flat_ward_leg_jet p q z i).deriv)
  rw [E]
  simp [physicalQ,gaugeInvariant,equatorSum,poleSum,tipDifferential]
  field_simp [P]
  ring

/-- The same shell perturbation works for all three independently
specified tip shifts, without any stationarity hypothesis. -/
theorem actual_flat_ward_three_independent_tips (p q r Q : ℝ)
    (P : p≠0) (B : q≠0) (R : r≠0) (u v w : TipDirections) :
    (∀ i j, HasDerivAt
      (fun t => flatWardSquaredEdge (flatWardShell Q t i) (flatWardShell Q t j)) 0 0) ∧
    (physicalQ p (fun i => deriv (fun t => flatWardSquaredEdge (flatWardTip p u t) (flatWardShell Q t i)) 0)=Q) ∧
    (physicalQ q (fun i => deriv (fun t => flatWardSquaredEdge (flatWardTip q v t) (flatWardShell Q t i)) 0)=Q) ∧
    (physicalQ r (fun i => deriv (fun t => flatWardSquaredEdge (flatWardTip r w t) (flatWardShell Q t i)) 0)=Q) :=
  ⟨actual_flat_ward_shell_lengths_stationary Q,actual_flat_ward_same_Q p Q P u,
    actual_flat_ward_same_Q q Q B v,actual_flat_ward_same_Q r Q R w⟩

#print axioms actual_flat_ward_every_tip_covector
#print axioms actual_flat_ward_leg_jet
#print axioms actual_flat_ward_three_independent_tips
end
end SAQG.Causal.FacetTransport
