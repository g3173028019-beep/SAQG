import Causal.ActualFlatClosedStarFrames
import Causal.QuadraticGluing

/-! The actual five tip-coordinate increments read back into each
independent slot of the eleven-length action. Same physical Q and
arbitrary four displacements anchor the stationary gluing probes. -/
namespace SAQG.Causal.FacetTransport
open ContinuousLinearMap
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 420000

def wardTip (z : CutCoordinates) : TipDirections := fun i => z i.castSucc
def wardLeg (p : ℝ) (z : CutCoordinates) (i : Link) : ℝ :=
  tipDifferential p (cutTipCovector (wardTip z)) i + if i=Link.U then p*z 4 else 0

def wardEndData (right : Bool) (p : ℝ) (z : CutCoordinates) : NorthLengthVariation :=
  let m := wardLeg p z
  if right then ![0,0,0,0,0,0,m .E₁,m .E₂,m .E₃,m .U,m .V]
  else ![0,m .E₁,m .E₂,m .E₃,m .U,m .V,0,0,0,0,0]

def wardEnd (right : Bool) (p : ℝ) : CutCoordinates→ₗ[ℝ]NorthLengthVariation where
  toFun := wardEndData right p
  map_add' := by
    intro u v
    ext i
    cases right <;> fin_cases i <;>
      simp [wardEndData,wardLeg,tipDifferential,cutTipCovector,wardTip,Pi.add_apply] <;> ring
  map_smul' := by
    intro a u
    ext i
    cases right <;> fin_cases i <;>
      simp [wardEndData,wardLeg,tipDifferential,cutTipCovector,wardTip,Pi.smul_apply,smul_eq_mul] <;> ring

theorem wardEnd_zero_pole (right : Bool) (p : ℝ) (z : CutCoordinates) :
    wardEnd right p z 0=0 := by cases right <;> rfl

theorem wardEnd_old_read (right : Bool) (p : ℝ) (z : CutCoordinates) (i : Link) :
    northLengthChange (wardEnd right p z) .old (.shell i)=if right then 0 else wardLeg p z i := by
  cases right <;> cases i <;> rfl

theorem wardEnd_new_read (right : Bool) (p : ℝ) (z : CutCoordinates) (i : Link) :
    northLengthChange (wardEnd right p z) .new (.shell i)=if right then wardLeg p z i else 0 := by
  cases right <;> cases i <;> rfl

theorem wardEnd_same_inserted_legs (p : ℝ) (z : CutCoordinates) (i : Link) :
    northLengthChange (wardEnd true p z) .new (.shell i)=
    northLengthChange (wardEnd false p z) .old (.shell i) := by
  rw [wardEnd_new_read,wardEnd_old_read]
  rfl

theorem actual_flat_middle_variation_end_split (x y : ℝ) (u v : CutCoordinates)
    (Q : ℝ) (E : u 4=Q) (F : v 4=Q) :
    let d := actualFlatMiddleVariation x y Q (wardTip u) (wardTip v)
    d=wardEnd false x u+wardEnd true y v+d 0•northPoleImpulse := by
  let d := actualFlatMiddleVariation x y Q (wardTip u) (wardTip v)
  have old (i : Link) : d (oldLengthSlot i)=wardLeg x u i := by
    have T := actual_flat_middle_variation_reads_each_length x y Q (wardTip u) (wardTip v) .old (.shell i)
    change d (oldLengthSlot i)=deriv (fun t => flatWardSquaredEdge (flatWardTip x (wardTip u) t) (flatWardShell Q t i)) 0 at T
    rw [(actual_flat_ward_leg_jet x Q (wardTip u) i).deriv] at T
    simpa only [wardLeg,E] using T
  have new (i : Link) : d (newLengthSlot i)=wardLeg y v i := by
    have T := actual_flat_middle_variation_reads_each_length x y Q (wardTip u) (wardTip v) .new (.shell i)
    change d (newLengthSlot i)=deriv (fun t => flatWardSquaredEdge (flatWardTip y (wardTip v) t) (flatWardShell Q t i)) 0 at T
    rw [(actual_flat_ward_leg_jet y Q (wardTip v) i).deriv] at T
    simpa only [wardLeg,F] using T
  change d=wardEnd false x u+wardEnd true y v+d 0•northPoleImpulse
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · change d 0=wardEnd false x u 0+wardEnd true y v 0+d 0*northPoleImpulse 0
    rw [wardEnd_zero_pole,wardEnd_zero_pole]
    simp [northPoleImpulse]
  · simpa [wardEnd,wardEndData,northPoleImpulse,oldLengthSlot] using old .E₁
  · simpa [wardEnd,wardEndData,northPoleImpulse,oldLengthSlot] using old .E₂
  · simpa [wardEnd,wardEndData,northPoleImpulse,oldLengthSlot] using old .E₃
  · simpa [wardEnd,wardEndData,northPoleImpulse,oldLengthSlot] using old .U
  · simpa [wardEnd,wardEndData,northPoleImpulse,oldLengthSlot] using old .V
  · simpa [wardEnd,wardEndData,northPoleImpulse,newLengthSlot] using new .E₁
  · simpa [wardEnd,wardEndData,northPoleImpulse,newLengthSlot] using new .E₂
  · simpa [wardEnd,wardEndData,northPoleImpulse,newLengthSlot] using new .E₃
  · simpa [wardEnd,wardEndData,northPoleImpulse,newLengthSlot] using new .U
  · simpa [wardEnd,wardEndData,northPoleImpulse,newLengthSlot] using new .V

#print axioms wardEnd_same_inserted_legs
#print axioms actual_flat_middle_variation_end_split
end
end SAQG.Causal.FacetTransport
