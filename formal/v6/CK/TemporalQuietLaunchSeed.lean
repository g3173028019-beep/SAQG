import CK.TemporalLaunchGauge
import Gravity.MaterialCKFreeData
import Gravity.MaterialActualHarmonicLaunchConditions
/-! The actual source launch on the quiet x-slice. The controlled normal
direction uses the manuscript harmonic gradient, not arbitrary
compatible velocity data. The native anchor leaves both true mark rows
unchanged. -/
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 1024

def quietHarmonicOffsetY (n : ℕ) (α β x z y : ℝ) (E : Fin 3→FieldOffsets) : FieldOffsets :=
  sourceTLaunch n 1 α x y • E 0 + ((1+α*x)*Real.sin ((n:ℝ)*y)) • E 1 + (β*z) • E 2

def quietNormalizedLaunchOffset (p : ChartParameters) (q : MovingInput) (ε : ℝ) (Y : FieldOffsets) : FieldOffsets :=
  Real.sqrt (1+ε^2*targetPair p.κ (offsetTangentLinear p q Y) (offsetTangentLinear p q Y)) •
    timeOffsetAnchor p+ε • Y

private theorem quietHarmonicOffset_linear_read
    (L : FieldOffsets→ₗ[ℝ]ℝ) (n : ℕ) (α β x z y : ℝ) (E : Fin 3→FieldOffsets) :
    L (quietHarmonicOffsetY n α β x z y E)=sourceTLaunch n 1 α x y*L (E 0)+
      ((1+α*x)*Real.sin ((n:ℝ)*y))*L (E 1)+(β*z)*L (E 2) := by
  unfold quietHarmonicOffsetY
  rw [map_add,map_add,map_smul,map_smul,map_smul]
  rfl

private theorem quietNormalizedOffset_linear_read
    (p : ChartParameters) (q : MovingInput) (L : FieldOffsets→ₗ[ℝ]ℝ) (ε : ℝ) (Y : FieldOffsets)
    (Z : L (timeOffsetAnchor p)=0) :
    L (quietNormalizedLaunchOffset p q ε Y)=ε*L Y := by
  unfold quietNormalizedLaunchOffset
  rw [map_add,map_smul,map_smul,Z,smul_zero,zero_add]
  rfl

theorem original_quiet_normalized_harmonic_offset_mark_rows
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (n : ℕ) (α β ε x z y : ℝ)
    (E : Fin 3→FieldOffsets)
    (eP₀ : actualCKMap p j N (timeOffsetAnchor p) 10=0) (eQ₀ : actualCKMap p j N (timeOffsetAnchor p) 11=0)
    (E₀ : actualCKMap p j N (E 0) 10=1 ∧ actualCKMap p j N (E 0) 11=0)
    (E₁ : actualCKMap p j N (E 1) 10=0 ∧ actualCKMap p j N (E 1) 11=1)
    (E₂ : actualCKMap p j N (E 2) 10=0 ∧ actualCKMap p j N (E 2) 11=0) :
    let Y:=quietHarmonicOffsetY n α β x z y E
    let V:=quietNormalizedLaunchOffset p j.point ε Y
    actualCKMap p j N V 10=sourceTLaunch n ε α x y ∧
    actualCKMap p j N V 11=ε*((1+α*x)*Real.sin ((n:ℝ)*y)) := by
  intro Y V
  change actualCKRow p j N 10 V=sourceTLaunch n ε α x y ∧
    actualCKRow p j N 11 V=ε*((1+α*x)*Real.sin ((n:ℝ)*y))
  rw [quietNormalizedOffset_linear_read p j.point (actualCKRow p j N 10) ε Y eP₀,
    quietNormalizedOffset_linear_read p j.point (actualCKRow p j N 11) ε Y eQ₀,
    show Y=quietHarmonicOffsetY n α β x z y E from rfl,
    quietHarmonicOffset_linear_read,quietHarmonicOffset_linear_read]
  change _*(_*(actualCKMap p j N (E 0) 10)+_*(actualCKMap p j N (E 1) 10)+_*(actualCKMap p j N (E 2) 10))=_ ∧
    _*(_*(actualCKMap p j N (E 0) 11)+_*(actualCKMap p j N (E 1) 11)+_*(actualCKMap p j N (E 2) 11))=_
  rw [E₀.1,E₀.2,E₁.1,E₁.2,E₂.1,E₂.2]
  simp only [mul_zero,mul_one,zero_add,add_zero]
  constructor
  · unfold sourceTLaunch
    ring
  · exact True.intro

theorem original_actual_quiet_normalized_launch_preserves_homogeneous_linear_gram_rows
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (n : ℕ) (α β ε x z y : ℝ)
    (E : Fin 3→FieldOffsets)
    (i : Fin 13) (Q : actualCKMap p j N (timeOffsetAnchor p) i=0)
    (H : ∀ a,actualCKMap p j N (E a) i=0) :
    actualCKMap p j N (quietNormalizedLaunchOffset p j.point ε (quietHarmonicOffsetY n α β x z y E)) i=0 := by
  change actualCKRow p j N i (quietNormalizedLaunchOffset p j.point ε (quietHarmonicOffsetY n α β x z y E))=0
  rw [quietNormalizedOffset_linear_read p j.point (actualCKRow p j N i) _ _ Q,quietHarmonicOffset_linear_read]
  change _*(_*(actualCKMap p j N (E 0) i)+_*(actualCKMap p j N (E 1) i)+_*(actualCKMap p j N (E 2) i))=_
  simp only [H,mul_zero,add_zero]

theorem original_quiet_normalized_offset_is_literal_source_velocity
    (p : ChartParameters) (q : MovingInput) (ε : ℝ) (Y : FieldOffsets) :
    offsetTangentLinear p q (quietNormalizedLaunchOffset p q ε Y)=
      actualMaterialLaunchVelocity p.κ ε (offsetTangentLinear p q (timeOffsetAnchor p)) (offsetTangentLinear p q Y) := by
  unfold quietNormalizedLaunchOffset actualMaterialLaunchVelocity actualMaterialLaunchLapse
  rw [map_add,map_smul,map_smul]

theorem original_quiet_normalized_offset_unit_timelike
    (p : ChartParameters) (q : MovingInput) (ε : ℝ) (Y : FieldOffsets)
    (T : targetPair p.κ (offsetTangentLinear p q (timeOffsetAnchor p))
      (offsetTangentLinear p q (timeOffsetAnchor p))= -1)
    (O : targetPair p.κ (offsetTangentLinear p q (timeOffsetAnchor p)) (offsetTangentLinear p q Y)=0)
    (S : 0≤targetPair p.κ (offsetTangentLinear p q Y) (offsetTangentLinear p q Y)) :
    let W:=offsetTangentLinear p q (quietNormalizedLaunchOffset p q ε Y)
    targetPair p.κ W W= -1 := by
  intro W
  rw [show W=offsetTangentLinear p q (quietNormalizedLaunchOffset p q ε Y) from rfl,
    original_quiet_normalized_offset_is_literal_source_velocity]
  exact (original_actual_normalized_launch_gram p.κ ε _ _ T O S).1

theorem original_quiet_normalized_harmonic_offset_has_prescribed_angular_flux
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent) (n : ℕ) (hn : n≠0) (α β ε x z y : ℝ)
    (E : Fin 3→FieldOffsets)
    (eP₀ : actualCKMap p j N (timeOffsetAnchor p) 10=0) (eQ₀ : actualCKMap p j N (timeOffsetAnchor p) 11=0)
    (E₀ : actualCKMap p j N (E 0) 10=1 ∧ actualCKMap p j N (E 0) 11=0)
    (E₁ : actualCKMap p j N (E 1) 10=0 ∧ actualCKMap p j N (E 1) 11=1)
    (E₂ : actualCKMap p j N (E 2) 10=0 ∧ actualCKMap p j N (E 2) 11=0) :
    let Y:=quietHarmonicOffsetY n α β x z y E
    let V:=quietNormalizedLaunchOffset p j.point ε Y
    actualCKMap p j N V 10=sourceTLaunch n ε α x y ∧
    actualCKMap p j N V 11= -deriv (sourceTLaunch n ε α x) y := by
  intro Y V
  obtain ⟨A,B⟩:=original_quiet_normalized_harmonic_offset_mark_rows p j N n α β ε x z y E eP₀ eQ₀ E₀ E₁ E₂
  refine ⟨A,?_⟩
  rw [B,(original_actual_source_launch_derivatives n hn 0 ε α x y).2.deriv]
  ring

#print axioms original_quiet_normalized_harmonic_offset_mark_rows
#print axioms original_actual_quiet_normalized_launch_preserves_homogeneous_linear_gram_rows
#print axioms original_quiet_normalized_offset_is_literal_source_velocity
#print axioms original_quiet_normalized_offset_unit_timelike
#print axioms original_quiet_normalized_harmonic_offset_has_prescribed_angular_flux
end
end SAQG.Sections.Gravity.MaterialExterior
