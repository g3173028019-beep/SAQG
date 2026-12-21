import Gravity.MaterialNashAngularSeam
import Section09ActualRegisteredRingMasks

/-! The real thirteen registered slots of the actual §9 immersion.
The two physical off-block pairs rotate with opposite half angles,
and every other source slot is unchanged. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialExterior
open SAQG.Sections.Gravity.MaterialMarkRemainder

def originalRotateRegisteredOffsets (y : ℝ) (v : FieldOffsets) : FieldOffsets :=
  let c := Real.cos (y/2)
  let s := Real.sin (y/2)
  ![v 0,v 1,v 2,v 3,v 4,
    c*v 5-s*v 6,s*v 5+c*v 6,
    c*v 7+s*v 8,-s*v 7+c*v 8,v 9,v 10,v 11,v 12]

theorem original_registered_slots_rotation_smooth :
    ContDiff ℝ ∞ (fun z : ℝ×FieldOffsets=>originalRotateRegisteredOffsets z.1 z.2) := by
  apply contDiff_pi.mpr
  intro i
  have C : ContDiff ℝ ∞ (fun z : ℝ×FieldOffsets=>Real.cos (z.1/2)) :=
    Real.contDiff_cos.comp (contDiff_fst.div_const _)
  have S : ContDiff ℝ ∞ (fun z : ℝ×FieldOffsets=>Real.sin (z.1/2)) :=
    Real.contDiff_sin.comp (contDiff_fst.div_const _)
  have V (j : Fin 13) : ContDiff ℝ ∞ (fun z : ℝ×FieldOffsets=>z.2 j) :=
    (contDiff_apply ℝ (fun _ : Fin 13=>ℝ) j).comp contDiff_snd
  fin_cases i
  · exact V 0
  · exact V 1
  · exact V 2
  · exact V 3
  · exact V 4
  · exact (C.mul (V 5)).sub (S.mul (V 6))
  · exact (S.mul (V 5)).add (C.mul (V 6))
  · exact (C.mul (V 7)).add (S.mul (V 8))
  · exact (S.neg.mul (V 7)).add (C.mul (V 8))
  · exact V 9
  · exact V 10
  · exact V 11
  · exact V 12

theorem original_registered_slots_rotation_inverse (y : ℝ) (v : FieldOffsets) :
    originalRotateRegisteredOffsets (-y) (originalRotateRegisteredOffsets y v)=v := by
  have hy : -y/2= -(y/2) := by ring
  have c := Real.sin_sq_add_cos_sq (y/2)
  funext i
  fin_cases i <;> simp [originalRotateRegisteredOffsets,hy,Real.cos_neg,Real.sin_neg]
  · linear_combination (v 5)*c
  · linear_combination (v 6)*c
  · linear_combination (v 7)*c
  · linear_combination (v 8)*c

theorem original_registered_slots_untwist_return (y : ℝ) (v : FieldOffsets) :
    originalRotateRegisteredOffsets (y+2*Real.pi) (originalRegisteredOffsetTwist v)=
      originalRotateRegisteredOffsets y v := by
  have hy : (y+2*Real.pi)/2=y/2+Real.pi := by ring
  have T : originalRegisteredOffsetTwist v=registeredDeckOffsets v := rfl
  rw [T]
  funext i
  fin_cases i <;> simp [originalRotateRegisteredOffsets,registeredDeckOffsets,hy,
    Real.cos_add_pi,Real.sin_add_pi]

def originalReadRegisteredHistory13 (u : MovingInput→FieldOffsets) (q : MovingInput) : MovingInput :=
  (q.1,originalRotateRegisteredOffsets (-cy q) (u q))

theorem original_registered_history13_readback (f : LiftedTube→FieldOffsets) (q : MovingInput) :
    originalReadRegisteredHistory13
      (fun q=>originalRotateRegisteredOffsets (cy q) (f (readLiftedPhysicalSite q.1))) q =
      actualHistoryInput f (readLiftedPhysicalSite q.1) := by
  unfold originalReadRegisteredHistory13
  rw [original_registered_slots_rotation_inverse]
  exact congrArg (fun b : Spacetime=>(b,f (readLiftedPhysicalSite q.1))) (physical_site_readLifted q.1).symm

theorem original_registered_history13_angular_return (f : LiftedTube→FieldOffsets)
    (T : ∀ q,f (materialAngularDeck q)=originalRegisteredOffsetTwist (f q)) (q : LiftedTube) :
    originalRotateRegisteredOffsets (materialAngularDeck q).2 (f (materialAngularDeck q))=
      originalRotateRegisteredOffsets q.2 (f q) := by
  rw [T]
  exact original_registered_slots_untwist_return q.2 (f q)

#print axioms original_registered_slots_rotation_smooth
#print axioms original_registered_slots_rotation_inverse
#print axioms original_registered_slots_untwist_return
#print axioms original_registered_history13_readback
#print axioms original_registered_history13_angular_return
end SAQG.Sections.Gravity.Smooth9.RingMask
