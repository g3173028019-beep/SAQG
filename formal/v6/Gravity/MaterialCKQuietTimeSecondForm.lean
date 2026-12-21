import Gravity.MaterialCKQuietWidthCovariant
import Gravity.MaterialCKQuietTimeMarkShift

/-! Full vector quiet mixed/time second form. The time column of the
literal laboratory/compact chart differentiates to a pure width
normal in every ordinary spatial direction, not only in its first
Cartesian component. This uses the same translated arc and compact
body with identically zero quiet time rate. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1450000
attribute [local irreducible] movingLaboratory movingU movingInv

def literalQuietTimeAxis : MovingInput := quietTimeWidthShift 1 0

def literalQuietArcRadius (q : MovingInput) : ℝ := 1+q.2 2

private theorem literal_quiet_time_axis_scale (t : ℝ) :
    t • literalQuietTimeAxis = quietTimeWidthShift t 0 := by
  simp [literalQuietTimeAxis,quietTimeWidthShift]

private theorem literal_quiet_time_axis_phase (p : ChartParameters) (q : MovingInput) (t : ℝ) :
    actualCircularArcPhase p (q+t • literalQuietTimeAxis) =
      actualCircularArcPhase p q+Real.sinh p.η*t := by
  rw [literal_quiet_time_axis_scale]
  unfold actualCircularArcPhase arcSource
  simp [quietTimeWidthShift,ct,cx,cz,mul_add]
  ring

def literalQuietTimeVelocity (p : ChartParameters) (q : MovingInput) : Tangent :=
  (![Real.cosh p.η, -(literalQuietArcRadius q * Real.sin (actualCircularArcPhase p q))*Real.sinh p.η,
    (literalQuietArcRadius q * Real.cos (actualCircularArcPhase p q))*Real.sinh p.η,0,0],0)

theorem original_actual_quiet_time_velocity_vector
    (p : ChartParameters) (q : MovingInput) (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q) :
    targetVelocity (movingLaboratory p) (movingU p) (movingInv p) literalQuietTimeAxis q =
      literalQuietTimeVelocity p q := by
  let S := fun t : ℝ=>q+t • literalQuietTimeAxis
  have hS : HasDerivAt S literalQuietTimeAxis 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const literalQuietTimeAxis).const_add q
  have S₀ : S 0=q := by simp [S]
  have hLab (i : Fin 5) := (hF.lab i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hS S₀.symm
  have hU := hF.compact.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hS S₀.symm
  have uC : (fun t=>movingU p (S t)) = fun _=>movingU p q := by
    funext t
    unfold S
    rw [literal_quiet_time_axis_scale]
    exact (actual_quiet_time_width_shift_preserves_mark_inputs p t 0 q ha hab).2.2.2.1
  apply Prod.ext
  · funext i
    let v := literalQuietTimeVelocity p q
    have A : HasDerivAt (fun t : ℝ=>actualCircularArcPhase p q+Real.sinh p.η*t) (Real.sinh p.η) 0 := by
      have G := ((hasDerivAt_id (0:ℝ)).const_mul (Real.sinh p.η)).const_add (actualCircularArcPhase p q)
      simpa only [id_eq,mul_one] using G
    have c := A.cos.const_mul (literalQuietArcRadius q)
    have s := (A.sin.const_mul (literalQuietArcRadius q)).const_add 2
    have Ra : ∀ t, literalQuietArcRadius (S t)=literalQuietArcRadius q := by
      intro t; simp [S,literal_quiet_time_axis_scale,literalQuietArcRadius,quietTimeWidthShift]
    have Ph : ∀ t, actualCircularArcPhase p (S t)=actualCircularArcPhase p q+Real.sinh p.η*t :=
      literal_quiet_time_axis_phase p q
    have P : HasDerivAt (fun t=>movingLaboratory p (S t) i) (v.1 i) 0 := by
      fin_cases i
      · have C := ((hasDerivAt_id (0:ℝ)).const_mul (Real.cosh p.η)).const_add
          (movingLaboratory p q 0)
        have H : (fun t=>movingLaboratory p (S t) 0) =
          fun t=>movingLaboratory p q 0+Real.cosh p.η*t := by
          funext t
          unfold movingLaboratory movingActualField S
          rw [literal_quiet_time_axis_scale]
          simp [quietTimeWidthShift,tSource,ct,cx,cz,mul_add]
          ring
        change HasDerivAt (fun t=>movingLaboratory p (S t) 0) (v.1 0) 0
        rw [H]
        simpa [v,literalQuietTimeVelocity] using C
      · have H : (fun t=>movingLaboratory p (S t) 1) =
          fun t=>literalQuietArcRadius q*Real.cos (actualCircularArcPhase p q+Real.sinh p.η*t) := by
          funext t
          unfold movingLaboratory movingActualField
          change literalQuietArcRadius (S t)*Real.cos (actualCircularArcPhase p (S t))=_
          rw [Ra,Ph]
        change HasDerivAt (fun t=>movingLaboratory p (S t) 1) (v.1 1) 0
        rw [H]
        simpa [v,literalQuietTimeVelocity,mul_assoc] using c
      · have H : (fun t=>movingLaboratory p (S t) 2) =
          fun t=>2+literalQuietArcRadius q*Real.sin (actualCircularArcPhase p q+Real.sinh p.η*t) := by
          funext t
          unfold movingLaboratory movingActualField
          change 2+literalQuietArcRadius (S t)*Real.sin (actualCircularArcPhase p (S t))=_
          rw [Ra,Ph]
        change HasDerivAt (fun t=>movingLaboratory p (S t) 2) (v.1 2) 0
        rw [H]
        simpa [v,literalQuietTimeVelocity,mul_assoc] using s
      · have H : (fun t=>movingLaboratory p (S t) 3) = fun _=>movingLaboratory p q 3 := by
          funext t
          unfold movingLaboratory movingActualField S
          rw [literal_quiet_time_axis_scale]
          simp [quietTimeWidthShift,cx,cy]
        change HasDerivAt (fun t=>movingLaboratory p (S t) 3) (v.1 3) 0
        rw [H]
        exact hasDerivAt_const 0 _
      · have H : (fun t=>movingLaboratory p (S t) 4) = fun _=>movingLaboratory p q 4 := by
          funext t
          unfold movingLaboratory movingActualField S
          rw [literal_quiet_time_axis_scale]
          simp [quietTimeWidthShift,cx,cy]
        change HasDerivAt (fun t=>movingLaboratory p (S t) 4) (v.1 4) 0
        rw [H]
        exact hasDerivAt_const 0 _
    exact (hLab i).unique P
  · change movingInv p q * fderiv ℝ (movingU p) q literalQuietTimeAxis = (0:M3)
    change HasDerivAt (fun t=>movingU p (S t)) (fderiv ℝ (movingU p) q literalQuietTimeAxis) 0 at hU
    rw [uC] at hU
    rw [hU.unique (hasDerivAt_const (0:ℝ) (movingU p q)),Matrix.mul_zero]

theorem original_actual_quiet_time_second_form_full_width
    (p : ChartParameters) (q d : MovingInput) (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (hphase : AnalyticAt ℝ (actualCircularArcPhase p) q) (hR : d.2 2=0) :
    secondForm (movingLaboratory p) (movingU p) (movingInv p) d literalQuietTimeAxis q =
      (-(literalQuietArcRadius q*Real.sinh p.η*scalarPartial (actualCircularArcPhase p) d q)) •
        actualCircularWidthNormal p q := by
  have eq : targetVelocity (movingLaboratory p) (movingU p) (movingInv p) literalQuietTimeAxis
      =ᶠ[𝓝 q] literalQuietTimeVelocity p :=
    hF.eventually.mono fun z h=>original_actual_quiet_time_velocity_vector p z ha hab h
  let ℓ := actualCircularArcPhase p
  let w : MovingInput→L[ℝ]ℝ :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 13=>ℝ) 2).comp
      (ContinuousLinearMap.snd ℝ Spacetime FieldOffsets)
  have Hrad : HasFDerivAt literalQuietArcRadius w q := w.hasFDerivAt.const_add 1
  have hw : w d=0 := hR
  have Hℓ := hphase.differentiableAt.hasFDerivAt
  have hs := ((Hrad.fun_mul Hℓ.sin).neg.mul_const (Real.sinh p.η)).fderiv
  have hc := ((Hrad.fun_mul Hℓ.cos).mul_const (Real.sinh p.η)).fderiv
  unfold secondForm covariant
  apply Prod.ext
  · funext i
    have B : (fun x=>(targetVelocity (movingLaboratory p) (movingU p) (movingInv p)
        literalQuietTimeAxis x).1 i) =ᶠ[𝓝 q] fun x=>(literalQuietTimeVelocity p x).1 i :=
      eq.mono fun _ h=>congrArg (fun v : Tangent=>v.1 i) h
    have J := B.fderiv_eq (𝕜:=ℝ)
    simp only [J]
    fin_cases i
    · change fderiv ℝ (fun _ : MovingInput=>Real.cosh p.η) q d = _; simp [actualCircularWidthNormal]
    · change fderiv ℝ (fun x=>-(literalQuietArcRadius x*Real.sin (ℓ x))*Real.sinh p.η) q d =
        -(literalQuietArcRadius q*Real.sinh p.η*fderiv ℝ ℓ q d)*Real.cos (ℓ q)
      change fderiv ℝ (fun x=>-(literalQuietArcRadius x*Real.sin (ℓ x))*Real.sinh p.η) q = _ at hs
      rw [hs]
      change Real.sinh p.η * -(literalQuietArcRadius q*(Real.cos (ℓ q)*fderiv ℝ ℓ q d) +
        Real.sin (ℓ q)*w d) = _
      rw [hw]
      ring
    · change fderiv ℝ (fun x=>(literalQuietArcRadius x*Real.cos (ℓ x))*Real.sinh p.η) q d =
        -(literalQuietArcRadius q*Real.sinh p.η*fderiv ℝ ℓ q d)*Real.sin (ℓ q)
      rw [hc]
      change Real.sinh p.η * (literalQuietArcRadius q*(-Real.sin (ℓ q)*fderiv ℝ ℓ q d) +
        Real.cos (ℓ q)*w d) = _
      rw [hw]
      ring
    · change fderiv ℝ (fun _ : MovingInput=>(0:ℝ)) q d = _; simp [actualCircularWidthNormal]
    · change fderiv ℝ (fun _ : MovingInput=>(0:ℝ)) q d = _; simp [actualCircularWidthNormal]
  · have B : (fun x=>(targetVelocity (movingLaboratory p) (movingU p) (movingInv p)
      literalQuietTimeAxis x).2) =ᶠ[𝓝 q] fun x=>(literalQuietTimeVelocity p x).2 :=
      eq.mono fun _ h=>congrArg Prod.snd h
    have J := B.fderiv_eq (𝕜:=ℝ)
    simp only [eq.eq_of_nhds,J]
    change compactCovRate (lieRate (movingU p) (movingInv p) d q) 0
      (fderiv ℝ (fun _ : MovingInput=>(0:M3)) q d)=_ 
    simp [compactCovRate,bracket,actualCircularWidthNormal]

#print axioms original_actual_quiet_time_velocity_vector
#print axioms original_actual_quiet_time_second_form_full_width
end
end SAQG.Sections.Gravity.MaterialGramConnection
