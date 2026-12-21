import Gravity.MaterialActualHarmonicReciprocal

/-! Exact original launch normalization and first mark cancellation
on the prepared native spatial section. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialSecondJets

theorem original_actual_normalized_launch_gram
    (κ ε : ℝ) (X Y : Tangent)
    (ht : targetPair κ X X= -1) (hy : targetPair κ X Y=0)
    (hn : 0≤targetPair κ Y Y) :
    targetPair κ (actualMaterialLaunchVelocity κ ε X Y) (actualMaterialLaunchVelocity κ ε X Y) = -1 ∧
    (∀ W : Tangent,targetPair κ X W=0 → targetPair κ Y W=0 →
      targetPair κ (actualMaterialLaunchVelocity κ ε X Y) W=0) := by
  let m := actualMaterialLaunchLapse κ ε Y
  have hy' := (targetPair_symm κ Y X).trans hy
  have mSq : m^2=1+ε^2*targetPair κ Y Y := Real.sq_sqrt (by positivity)
  constructor
  · change targetPair κ (m • X+ε • Y) (m • X+ε • Y)=_
    rw [targetPair_add_left,targetPair_add_right,targetPair_add_right]
    simp only [original_target_pair_smul_left,original_target_pair_smul_right,ht,hy,hy',
      mul_zero,add_zero,zero_add]
    nlinarith only [mSq]
  · intro W h₁ h₂
    change targetPair κ (m • X+ε • Y) W=_
    rw [targetPair_add_left,original_target_pair_smul_left,original_target_pair_smul_left,h₁,h₂]
    ring

def actualHarmonicSpatialLine (x z y : ℝ) : MovingInput := ((0,x,z,y),0)

/-- Exact source scalar mark cancellation for literal Y, also for the
normalized X_t^ε when the quiet velocity has both mark readings zero.
The supplied P,Q identities are on the chosen original seed field. -/
theorem original_actual_harmonic_launch_first_mark_zero
    (κ ε n α β x z : ℝ) (hn : n≠0) (X E₁ E₂ E₃ : MovingInput→Tangent)
    (P Q : ℝ→ Tangent →ₗ[ℝ] ℝ)
    (qX : ∀ y,P y (X (actualHarmonicSpatialLine x z y))=0 ∧
      Q y (X (actualHarmonicSpatialLine x z y))=0)
    (r₁ : ∀ y,P y (E₁ (actualHarmonicSpatialLine x z y))=1 ∧
      Q y (E₁ (actualHarmonicSpatialLine x z y))=0)
    (r₂ : ∀ y,P y (E₂ (actualHarmonicSpatialLine x z y))=0 ∧
      Q y (E₂ (actualHarmonicSpatialLine x z y))=1)
    (r₃ : ∀ y,P y (E₃ (actualHarmonicSpatialLine x z y))=0 ∧
      Q y (E₃ (actualHarmonicSpatialLine x z y))=0) :
    let V := fun y=>let q := actualHarmonicSpatialLine x z y
      actualMaterialLaunchVelocity κ ε (X q) (actualJointHarmonicLaunch n α β E₁ E₂ E₃ q)
    ∀ y, deriv (fun a=>P a (V a)) y+Q y (V y)=0 := by
  intro V y
  have PP : (fun a=>P a (V a))=fun a=>ε*((1+α*x)*Real.cos (n*a)/n) := by
    funext a
    simp [V,actualMaterialLaunchVelocity,actualJointHarmonicLaunch,(qX a).1,(r₁ a).1,(r₂ a).1,(r₃ a).1]
    simp [actualLaunchSeedOne,actualHarmonicSpatialLine,cx,cy]
  have QQ : Q y (V y)=ε*((1+α*x)*Real.sin (n*y)) := by
    simp [V,actualMaterialLaunchVelocity,actualJointHarmonicLaunch,(qX y).2,(r₁ y).2,(r₂ y).2,(r₃ y).2]
    simp [actualLaunchSeedTwo,actualHarmonicSpatialLine,cx,cy]
  rw [PP,QQ]
  have D := (((((hasDerivAt_id y).const_mul n).cos.const_mul (1+α*x)).div_const n).const_mul ε)
  simp only [id_eq,mul_one] at D
  rw [D.deriv]
  change ε*((1+α*x)*(-Real.sin (n*y)*n)/n)+ε*((1+α*x)*Real.sin (n*y))=0
  field_simp [hn]
  ring

#print axioms original_actual_normalized_launch_gram
#print axioms original_actual_harmonic_launch_first_mark_zero
end SAQG.Sections.Gravity.MaterialGramConnection
