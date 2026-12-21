import Gravity.MaterialQuietMarkQ
import Gravity.MaterialQuietNativeFrame

/-! Literal two measured directions in the actual quiet offset chart,
including exact normalization of the angular slip and compact phase.
This does not assert uncorrected phase is P-null off the quiet ring. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator ComplexConjugate Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialPhaseBounds
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 850000

def quietSlipR (p : ChartParameters) (y : ℝ) : M3 := (-2/p.d^2:ℝ) • J y

def quietSlipOffset (p : ChartParameters) (y : ℝ) : FieldOffsets :=
  let n := quietSlipR p y
  ![0,0,0,0,2/(B p.S0 p.d 0)^2,(n 0 2).re,(n 0 2).im,(n 1 2).re,(n 1 2).im,0,0,0,0]

def quietPhaseOffset (p : ChartParameters) : FieldOffsets :=
  ![0,0,0,0,0,0,0,0,0,0,0,0,-(1/(p.d*phaseHeight p.κ p.θ))]

private theorem quietPhase_pos (p : ChartParameters) (hκ : 0<p.κ)
    (hθ : 0<p.θ) (hθπ : p.θ<Real.pi) : 0<phaseHeight p.κ p.θ :=
  mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (by linarith [Real.pi_pos]))

theorem literal_quiet_two_registration_readings (p : ChartParameters) (y : ℝ)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hκ : 0<p.κ) (hd : 0<p.d)
    (hκd : p.d^2=3*p.κ/2) (hθ : 0<p.θ) (hθπ : p.θ<Real.pi)
    (hB : B p.S0 p.d 0≠0)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (equatorPoint y))
    (hM : ∀ a, AnalyticAt ℝ (movingActualMark p) (equatorAngularJet a)) :
    (covectorP (movingActualMark p) (equatorAngularJet y) (offsetDirection (quietSlipOffset p y)),
      covectorQ (movingActualMark p) equatorAngularJet y (offsetDirection (quietSlipOffset p y)))=(1,0) ∧
    (covectorP (movingActualMark p) (equatorAngularJet y) (offsetDirection (quietPhaseOffset p)),
      covectorQ (movingActualMark p) equatorAngularJet y (offsetDirection (quietPhaseOffset p)))=(0,1) := by
  have hL := (quietPhase_pos p hκ hθ hθπ).ne'
  constructor <;> apply Prod.ext
  · rw [actual_quiet_offset_P p y _ ha hab (hM y)]
    simp [quietSlipOffset]
    field_simp [hB]
  · rw [actual_quiet_offset_Q p y _ ha hab hκ hd hκd hF hM]
    simp [quietHeightRate,heightLinearOffset,quietSlipOffset]
  · rw [actual_quiet_offset_P p y _ ha hab (hM y)]
    simp [quietPhaseOffset]
  · rw [actual_quiet_offset_Q p y _ ha hab hκ hd hκd hF hM]
    have hr : quietPhaseOffset p 3=0 := by simp [quietPhaseOffset]
    have hH : quietHeightRate p (quietPhaseOffset p)=
        phaseHeight p.κ p.θ*-(1/(p.d*phaseHeight p.κ p.θ)) := by
      simp [quietHeightRate,heightLinearOffset,quietPhaseOffset,phaseHeight]
    change B p.S0 p.d 0*quietPhaseOffset p 3-p.d*quietHeightRate p (quietPhaseOffset p)=1
    rw [hr,hH]
    field_simp [hd.ne',hL] <;> ring

def meridianQuietOffset (p : ChartParameters) (db df : ℝ) : FieldOffsets :=
  let L := -p.a*meridianFsRate*df
  ![Real.sinh p.η*L,Real.cosh p.η*L,0,db,0,0,0,0,0,
    -meridianFsRate*df,shearRate p.a p.b*df,0,0]

theorem quiet_meridian_height_read_actual (p : ChartParameters) (db df : ℝ)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1) :
    quietHeightRate p (meridianQuietOffset p db df)=df := by
  let L := -p.a*meridianFsRate*df
  have hboost : -Real.sinh p.η*(Real.sinh p.η*L)+Real.cosh p.η*(Real.cosh p.η*L)=L := by
    linear_combination L * Real.cosh_sq_sub_sinh_sq p.η
  have hc : p.a*p.b*shearRate p.a p.b=p.b^2*meridianFsRate := by
    unfold shearRate
    field_simp [ha] <;> ring
  have hs : Real.sqrt 2 ^ 2=(2:ℝ) := Real.sq_sqrt (by positivity)
  have hS : Real.sqrt 2≠0 := by positivity
  have h0 : meridianQuietOffset p db df 0=Real.sinh p.η*L := by
    simp [meridianQuietOffset,L]
  have h1 : meridianQuietOffset p db df 1=Real.cosh p.η*L := by
    simp [meridianQuietOffset,L]
  have h9 : meridianQuietOffset p db df 9= -meridianFsRate*df := by
    simp [meridianQuietOffset]
  have h10 : meridianQuietOffset p db df 10=shearRate p.a p.b*df := by
    simp [meridianQuietOffset]
  have h12 : meridianQuietOffset p db df 12=0 := by simp [meridianQuietOffset]
  unfold quietHeightRate heightLinearOffset
  rw [h0,h1,h9,h10,h12,hboost,mul_zero,add_zero]
  have hRate : -p.a*L+p.a*p.b*(shearRate p.a p.b*df)-(-meridianFsRate*df)=
      (p.a^2+p.b^2+1)*meridianFsRate*df := by
    rw [← mul_assoc (p.a*p.b) (shearRate p.a p.b),hc]
    unfold L
    ring
  rw [hRate,hab]
  unfold meridianFsRate
  field_simp [hS] <;> nlinarith only [congrArg (fun t : ℝ => df*t) hs]


theorem literal_quiet_meridian_registration (p : ChartParameters) (y db df : ℝ)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hκ : 0<p.κ) (hd : 0<p.d)
    (hκd : p.d^2=3*p.κ/2)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (equatorPoint y))
    (hM : ∀ a, AnalyticAt ℝ (movingActualMark p) (equatorAngularJet a)) :
    (covectorP (movingActualMark p) (equatorAngularJet y) (offsetDirection (meridianQuietOffset p db df)),
      covectorQ (movingActualMark p) equatorAngularJet y (offsetDirection (meridianQuietOffset p db df))) =
      (0,B p.S0 p.d 0*db-p.d*df) := by
  apply Prod.ext
  · rw [actual_quiet_offset_P p y _ ha hab (hM y)]
    simp [meridianQuietOffset]
  · rw [actual_quiet_offset_Q p y _ ha hab hκ hd hκd hF hM,
      quiet_meridian_height_read_actual p db df ha hab]
    rfl

def offQuietOffset (R : M3) : FieldOffsets :=
  ![0,0,0,0,0,(R 0 2).re,(R 0 2).im,(R 1 2).re,(R 1 2).im,0,0,0,0]

def quietH0Offset (p : ChartParameters) (A₀ : ℝ) (R₀ : M3) : FieldOffsets :=
  meridianQuietOffset p (A₀/(B p.S0 p.d 0)) (-p.d*A₀/(B p.S0 p.d 0)^2)+offQuietOffset R₀

def quietE3Offset (p : ChartParameters) (A₀ : ℝ) (R₀ : M3) : FieldOffsets :=
  quietH0Offset p A₀ R₀ - (p.S0^2*A₀/(B p.S0 p.d 0)^2) • quietPhaseOffset p

/-- The actual literal Q readout of the compensated meridian plus off
block displacement is the source expression before removing the phase
component. No claim about Gram-kernel membership is made here. -/
theorem literal_quiet_H0_registration (p : ChartParameters) (y A₀ : ℝ) (R₀ : M3)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hκ : 0<p.κ) (hd : 0<p.d)
    (hκd : p.d^2=3*p.κ/2) (hB0 : 0<p.S0^2-p.d^2)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (equatorPoint y))
    (hM : ∀ a, AnalyticAt ℝ (movingActualMark p) (equatorAngularJet a)) :
    (covectorP (movingActualMark p) (equatorAngularJet y)
      (offsetDirection (quietH0Offset p A₀ R₀)),
      covectorQ (movingActualMark p) equatorAngularJet y
        (offsetDirection (quietH0Offset p A₀ R₀)))=
      (0,p.S0^2*A₀/(B p.S0 p.d 0)^2) := by
  have hSq : (B p.S0 p.d 0)^2=p.S0^2-p.d^2 := by
    simpa [B,S] using Real.sq_sqrt hB0.le
  have hB : B p.S0 p.d 0≠0 := by
    exact (equator_positive_radius p.S0 p.d hB0).ne'
  have hH (v : FieldOffsets) :
      quietHeightRate p (v+offQuietOffset R₀)=quietHeightRate p v := by
    simp [quietHeightRate,heightLinearOffset,offQuietOffset]
  apply Prod.ext
  · rw [actual_quiet_offset_P p y _ ha hab (hM y)]
    simp [quietH0Offset,meridianQuietOffset,offQuietOffset]
  · rw [actual_quiet_offset_Q p y _ ha hab hκ hd hκd hF hM]
    have hR : quietH0Offset p A₀ R₀ 3=A₀/(B p.S0 p.d 0) := by
      simp [quietH0Offset,meridianQuietOffset,offQuietOffset]
    have hHeight : quietHeightRate p (quietH0Offset p A₀ R₀)= -p.d*A₀/(B p.S0 p.d 0)^2 := by
      unfold quietH0Offset
      rw [hH,quiet_meridian_height_read_actual p _ _ ha hab]
    change B p.S0 p.d 0*quietH0Offset p A₀ R₀ 3-p.d*quietHeightRate p (quietH0Offset p A₀ R₀)=
      p.S0^2*A₀/(B p.S0 p.d 0)^2
    rw [hR,hHeight]
    calc
      _ = (A₀*((B p.S0 p.d 0)^2+p.d^2))/(B p.S0 p.d 0)^2 := by
        field_simp [hB] <;> ring
      _ = _ := by rw [hSq]; ring

theorem literal_quiet_E3_registration_zero (p : ChartParameters) (y A₀ : ℝ) (R₀ : M3)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hκ : 0<p.κ) (hd : 0<p.d)
    (hκd : p.d^2=3*p.κ/2) (hB0 : 0<p.S0^2-p.d^2) (hθ : 0<p.θ) (hθπ : p.θ<Real.pi)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (equatorPoint y))
    (hM : ∀ a, AnalyticAt ℝ (movingActualMark p) (equatorAngularJet a)) :
    (covectorP (movingActualMark p) (equatorAngularJet y)
      (offsetDirection (quietE3Offset p A₀ R₀)),
      covectorQ (movingActualMark p) equatorAngularJet y
        (offsetDirection (quietE3Offset p A₀ R₀)))=(0,0) := by
  let g := p.S0^2*A₀/(B p.S0 p.d 0)^2
  have ho : offsetDirection (quietE3Offset p A₀ R₀)=
      offsetDirection (quietH0Offset p A₀ R₀)-g • offsetDirection (quietPhaseOffset p) := by
    apply Prod.ext
    · simp [offsetDirection]
    · rfl
  have hH := literal_quiet_H0_registration p y A₀ R₀ ha hab hκ hd hκd hB0 hF hM
  have hPhase := (literal_quiet_two_registration_readings p y ha hab hκ hd hκd hθ hθπ
    (equator_positive_radius p.S0 p.d hB0).ne' hF hM).2
  have hP₀ := congrArg Prod.fst hH
  have hQ₀ := congrArg Prod.snd hH
  have hPφ := congrArg Prod.fst hPhase
  have hQφ := congrArg Prod.snd hPhase
  dsimp only at hP₀ hQ₀ hPφ hQφ
  rw [ho]
  simp only [map_sub,map_smul,hP₀,hPφ,hQ₀,hQφ,smul_eq_mul,mul_zero,sub_zero,mul_one,g,sub_self]

#print axioms literal_quiet_E3_registration_zero
#print axioms literal_quiet_H0_registration
#print axioms literal_quiet_meridian_registration
#print axioms literal_quiet_two_registration_readings
end
end SAQG.Sections.Gravity.MaterialGramConnection

