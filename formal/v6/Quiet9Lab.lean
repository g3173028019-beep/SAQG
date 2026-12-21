import Quiet9Compact

/-! Laboratory projection of the same mixed derivative, plus the time entries. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.Quiet9
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2200
attribute [local irreducible] movingLaboratory movingU movingInv


open SAQG.Sections.Gravity.QuietAnalyticMeridian

def longOffset (p : ChartParameters) (z x : ℝ) : ℝ :=
  p.b*(z-p.b*F p x/p.a)-p.a*F p x
def longRate (p : ChartParameters) : ℝ := p.b*(0-l p)-p.a*meridianFsRate
def arcRate (p : ChartParameters) : ℝ := Real.cosh p.η * longRate p

theorem long_deriv (p : ChartParameters) (z : ℝ)
    (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    HasDerivAt (longOffset p z) (longRate p) 0 := by
  have dF := (source_rates p hd hh).1
  have dz := (hasDerivAt_const (0:ℝ) z).fun_sub ((dF.const_mul p.b).div_const p.a)
  exact (dz.const_mul p.b).fun_sub (dF.const_mul p.a)

def wLab (p : ChartParameters) (z : ℝ) : Laboratory :=
  ![Real.sinh p.η*longRate p,
    -Real.sin (bWidth p.b p.η*z)*arcRate p,
    Real.cos (bWidth p.b p.η*z)*arcRate p,0,0]

private theorem path_lab (p : ChartParameters) (y z x : ℝ) :
    movingLaboratory p (path p y z x) =
      ![Real.sinh p.η*longOffset p z x, Real.cos (Real.cosh p.η*longOffset p z x),
        2+Real.sin (Real.cosh p.η*longOffset p z x),
        B p.S0 p.d x*Real.cos y,B p.S0 p.d x*Real.sin y] := by
  simp [movingLaboratory,movingActualField,path,tSource,arcSource,ct,cx,cz,cy,longOffset,F]

theorem w_lab_rate (p : ChartParameters) (y z : ℝ)
    (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (w p) (atZ y z)).1 =
      wLab p z := by
  funext i
  have D := ((analytic_z p y z hd hh).lab i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (path_deriv p y z hd hh) (path_zero p y z).symm
  change HasDerivAt (fun x => movingLaboratory p (path p y z x) i)
    (fderiv ℝ (fun q => movingLaboratory p q i) (atZ y z) (w p)) 0 at D
  simp only [path_lab] at D
  apply D.unique
  have dL := long_deriv p z hd hh
  have dA := dL.const_mul (Real.cosh p.η)
  have hA : Real.cosh p.η*longOffset p z 0 = bWidth p.b p.η*z := by
    simp [longOffset,bWidth]
    ring
  have dB := (source_rates p hd hh).2.2
  fin_cases i
  · exact dL.const_mul (Real.sinh p.η)
  · simpa [wLab,hA,arcRate,mul_neg] using dA.cos
  · simpa [wLab,hA,arcRate] using dA.sin.const_add 2
  · simpa [wLab] using dB.mul_const (Real.cos y)
  · simpa [wLab] using dB.mul_const (Real.sin y)

theorem wz (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    form p y (w p) d2 = (-(bWidth p.b p.η*arcRate p)) • temporalQuietWidth := by
  rw [symm p y hd hh]
  have h := analytic_z p y 0 hd hh
  have V := targetVelocity_analytic h.lab h.compact h.inverse (w p)
  let X := targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (w p)
  apply Prod.ext
  · funext i
    have D := (V.1 i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (atZ_deriv y) rfl
    change HasDerivAt (fun z => (X (atZ y z)).1 i) (fderiv ℝ (fun q => (X q).1 i) (atZ y 0) d2) 0 at D
    have e (z : ℝ) : (X (atZ y z)).1 = wLab p z := w_lab_rate p y z hd hh
    simp only [e] at D
    apply D.unique
    have arg := (hasDerivAt_id' (0:ℝ)).const_mul (bWidth p.b p.η)
    fin_cases i
    · simpa [wLab,temporalQuietWidth] using hasDerivAt_const (0:ℝ) (Real.sinh p.η*longRate p)
    · simpa [wLab,temporalQuietWidth] using arg.sin.neg.mul_const (arcRate p)
    · simpa [wLab,temporalQuietWidth] using arg.cos.mul_const (arcRate p)
    · simpa [wLab,temporalQuietWidth] using hasDerivAt_const (0:ℝ) (0:ℝ)
    · simpa [wLab,temporalQuietWidth] using hasDerivAt_const (0:ℝ) (0:ℝ)
  · rw [compact_wz p y hd hh]
    simp [temporalQuietWidth]

theorem phase_analytic (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    AnalyticAt ℝ (actualCircularArcPhase p) (temporalQuietRing 0 y) := by
  let q := temporalQuietRing 0 y
  obtain ⟨R,hR,h⟩ := meridian_tube_exists p.S0 p.d hh
  have hq : cx q ∈ Set.Ioo (-R) R := ⟨neg_lt_zero.mpr hR,hR⟩
  have hx : AnalyticAt ℝ cx q := analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  have ht : AnalyticAt ℝ ct q := analyticAt_fst.comp analyticAt_fst
  have hz : AnalyticAt ℝ cz q := analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
  have ho : AnalyticAt ℝ (fun u : MovingInput => u.2 1) q :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 13=>ℝ) 1).analyticAt _).comp analyticAt_snd
  have hB := real_meridian_B_analytic p.S0 p.d (cx q) (h _ hq).1
  have hf : AnalyticAt ℝ (fun u => f p.S0 p.d (cx u)) q :=
    (((hB.pow 2).sub analyticAt_const).div_const).comp hx
  have hZ : AnalyticAt ℝ (fun u => Z p.S0 p.d (cx u)) q :=
    (real_meridian_Z_analytic_at p.S0 p.d R (cx q) hd hR hq h).comp hx
  have hl : AnalyticAt ℝ (fun u => p.b*cz u-p.a*F p (cx u)) q :=
    (analyticAt_const.mul hz).sub (analyticAt_const.mul ((hf.add hZ).div_const))
  exact ((analyticAt_const.mul ht).add (analyticAt_const.mul hl)).add ho

theorem time_entries (p : ChartParameters) (y : ℝ)
    (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2)
    (ha : p.a ≠ 0) (hab : p.a^2+p.b^2=1) :
    form p y d0 d0 = (-(Real.sinh p.η*Real.sinh p.η)) • temporalQuietWidth ∧
      form p y d0 d3 = 0 := by
  let q := temporalQuietRing 0 y
  have hp := phase_analytic p y hd hh
  have h := analytic_z p y 0 hd hh
  have g (u : MovingInput) (hu : u.2 2 = 0) :
      form p y u d0 = (-(literalQuietArcRadius q*Real.sinh p.η*
        scalarPartial (actualCircularArcPhase p) u q)) • actualCircularWidthNormal p q :=
    original_actual_quiet_time_second_form_full_width p q u ha hab h hp hu
  have h0 : actualCircularArcPhase p q = 0 := by
    simp [actualCircularArcPhase,q,temporalQuietRing,arcSource,
      ct,cx,cz,f,Z]
  have hw : actualCircularWidthNormal p q = temporalQuietWidth := by
    simp [actualCircularWidthNormal,temporalQuietWidth,h0]
  have hr : literalQuietArcRadius q = 1 := by simp [literalQuietArcRadius,q,temporalQuietRing]
  have tPath : HasDerivAt (fun s => temporalQuietRing s y) d0 0 := by
    have e : d0 = (((1,0,0,0),0):MovingInput) := by
      simp [d0,literalQuietTimeAxis,quietTimeWidthShift]
    rw [e]
    exact ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 ((0,0,y):ℝ×ℝ×ℝ))).prodMk
      (hasDerivAt_const 0 (0:FieldOffsets))
  have yPath : HasDerivAt (fun s => temporalQuietRing 0 (y+s)) d3 0 := by
    exact (((hasDerivAt_const 0 (0:ℝ)).prodMk ((hasDerivAt_const 0 (0:ℝ)).prodMk
      ((hasDerivAt_const 0 (0:ℝ)).prodMk ((hasDerivAt_id' (0:ℝ)).const_add y)))).prodMk
        (hasDerivAt_const 0 (0:FieldOffsets)))
  have ph (t a : ℝ) : actualCircularArcPhase p (temporalQuietRing t a) = Real.sinh p.η*t := by
    rw [actualCircularArcPhase,actual_quiet_arc_phase_on_time_line]
    simp [temporalQuietRing]
  have dt := hp.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 tPath rfl
  have dy := hp.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 yPath (by simp)
  simp only [Function.comp_def,ph,mul_zero] at dt dy
  have pt : scalarPartial (actualCircularArcPhase p) d0 q = Real.sinh p.η :=
    dt.unique (by simpa using (hasDerivAt_id' (0:ℝ)).const_mul (Real.sinh p.η))
  have py : scalarPartial (actualCircularArcPhase p) d3 q = 0 := dy.unique (hasDerivAt_const _ _)
  constructor
  · rw [g d0 (by simp [d0,literalQuietTimeAxis,quietTimeWidthShift]),pt,hw,hr,one_mul]
  · rw [symm p y hd hh,g d3 rfl,py,mul_zero,neg_zero,zero_smul]

#print axioms wz
#print axioms time_entries
end
end SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

