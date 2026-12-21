import Gravity.MaterialFullPullbackVariation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! §9 ll.2634–2640: exact corrected moving normal on the native
laboratory/compact target. Isolate its scaled mixed coefficient before
taking a perturbative limit. No assertion that the full analytic
periodic history exists. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace SAQG.Sections.Gravity.MaterialGramConnection

private theorem pairScaleLeft (κ a : ℝ) (Y V : Tangent) :
    targetPair κ (a • Y) V = a * targetPair κ Y V :=
  (targetLowering κ V).map_smul a Y

private theorem pairScaleRight (κ a : ℝ) (Y V : Tangent) :
    targetPair κ Y (a • V) = a * targetPair κ Y V := by
  rw [targetPair_symm κ Y (a • V),pairScaleLeft,targetPair_symm κ V Y]

def actualMaterialLaunchLapse (κ ε : ℝ) (Y : Tangent) : ℝ :=
  Real.sqrt (1+ε^2*targetPair κ Y Y)

def actualMaterialLaunchVelocity (κ ε : ℝ) (X Y : Tangent) : Tangent :=
  actualMaterialLaunchLapse κ ε Y • X + ε • Y

def actualCorrectedMovingNormal (κ ε : ℝ) (X Y E : Tangent) : Tangent :=
  E+(ε*targetPair κ E Y/actualMaterialLaunchLapse κ ε Y) • X

theorem original_actual_corrected_normal_orthogonal_to_launch
    (κ ε : ℝ) (X Y E : Tangent) (ht : targetPair κ X X= -1)
    (hy : targetPair κ X Y=0) (he : targetPair κ E X=0)
    (hpos : 0<1+ε^2*targetPair κ Y Y) :
    targetPair κ (actualCorrectedMovingNormal κ ε X Y E)
      (actualMaterialLaunchVelocity κ ε X Y)=0 := by
  let a := actualMaterialLaunchLapse κ ε Y
  have ha : a≠0 := (Real.sqrt_pos.2 hpos).ne'
  change targetPair κ (E+(ε*targetPair κ E Y/a) • X) (a • X+ε • Y)=0
  simp only [targetPair_add_left,targetPair_add_right,pairScaleLeft,pairScaleRight,ht,hy,he]
  field_simp [ha]
  ring

theorem original_actual_corrected_normal_keeps_spatial_rows
    (κ ε : ℝ) (X Y E B : Tangent) (hx : targetPair κ X B=0) :
    targetPair κ (actualCorrectedMovingNormal κ ε X Y E) B=targetPair κ E B := by
  simp [actualCorrectedMovingNormal,targetPair_add_left,pairScaleLeft,hx]

/-- With the actual covariant derivative product rule written in its
coefficients (dLapse, λ, ε), the scaled mixed correction has an exact
right-hand side. In the source quiet geometry both projections of A
and the X-projection of Z vanish, so only the lapse derivative remains.
Keep these geometry rows visible instead of identifying an arbitrary
derivative with the paper's leading mixed matrix. -/
theorem original_actual_corrected_mixed_row
    (κ ε dLapse : ℝ) (X Y E A Z : Tangent)
    (ht : targetPair κ X X= -1) (he : targetPair κ E X=0)
    (hEA : targetPair κ E A=0) (hXA : targetPair κ X A=0)
    (hXZ : targetPair κ X Z=0) :
    let L := actualMaterialLaunchLapse κ ε Y
    targetPair κ (actualCorrectedMovingNormal κ ε X Y E)
      (dLapse • X+ L • A+ ε • Z) =
    ε*(targetPair κ E Z-targetPair κ E Y*dLapse/L) := by
  intro L
  change targetPair κ (E+(ε*targetPair κ E Y/L) • X) (dLapse • X+L • A+ε • Z)=_
  simp only [targetPair_add_left,targetPair_add_right,pairScaleLeft,pairScaleRight,ht,he,hEA,hXA,hXZ]
  ring

/-- The exact derivative of the positive time-normalizing lapse is
quadratic in launch amplitude. In particular this proves the order of
the one correction that survives the exact mixed-row identity. -/
theorem original_actual_material_launch_lapse_rate {dS q ε : ℝ} {Ynorm : ℝ→ℝ}
    (hs : HasDerivAt Ynorm dS q) (hn : 0<1+ε^2*Ynorm q) :
    HasDerivAt (fun x=>Real.sqrt (1+ε^2*Ynorm x))
      (ε^2*dS/(2*Real.sqrt (1+ε^2*Ynorm q))) q := by
  have H : HasDerivAt (fun x=>1+ε^2*Ynorm x) (ε^2*dS) q := (hs.const_mul (ε^2)).const_add 1
  simpa only using H.sqrt hn.ne'

#print axioms original_actual_corrected_normal_orthogonal_to_launch
#print axioms original_actual_corrected_normal_keeps_spatial_rows
#print axioms original_actual_corrected_mixed_row
#print axioms original_actual_material_launch_lapse_rate
end SAQG.Sections.Gravity.MaterialGramConnection
