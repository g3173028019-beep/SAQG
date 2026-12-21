import Gravity.MaterialCKActualTemporalDriveResponse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The quiet δ=0 laboratory arc transport in the source's exact
positive-width chart. The compact body component is held fixed;
the derivative of a width-orthogonal vector lies on the actual width
normal. This proves the geometric rotation identity, distinct from
identifying the solved variation with a candidate extended history. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open scoped Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1000000

def temporalQuietWidth : Tangent := (![0,1,0,0,0],0)

def temporalQuietRing (t y : ℝ) : MovingInput := ((t,0,0,y),0)

theorem actual_quiet_arc_phase_on_time_line (c : ChartParameters) (t y : ℝ) :
    arcSource c (temporalQuietRing t y)=Real.sinh c.η*t := by
  have hf : f c.S0 c.d 0=0 := by simp [f]
  have hz : Z c.S0 c.d 0=0 := by simp [Z]
  simp [arcSource,temporalQuietRing,ct,cx,cz,hf,hz]

def temporalQuietArcTransport (c : ChartParameters) (y : ℝ) (W : Tangent) (t : ℝ) : Tangent :=
  let l := arcSource c (temporalQuietRing t y)
  (![W.1 0,Real.cos l * W.1 1 - Real.sin l * W.1 2,
    Real.sin l * W.1 1 + Real.cos l * W.1 2,W.1 3,W.1 4],W.2)

theorem actual_quiet_arc_transport_pair_width (κ : ℝ) (W : Tangent) :
    targetPair κ W temporalQuietWidth = W.1 1 := by
  simp [temporalQuietWidth,targetPair,laboratoryPair,pair]

theorem actual_quiet_arc_width_derivative (c : ChartParameters) (y : ℝ) (W : Tangent)
    (hW : targetPair c.κ W temporalQuietWidth=0) :
    HasDerivAt (temporalQuietArcTransport c y W)
      ((-(Real.sinh c.η * W.1 2)) • temporalQuietWidth) 0 := by
  have h₁ : W.1 1=0 := (actual_quiet_arc_transport_pair_width c.κ W).symm.trans hW
  let a := Real.sinh c.η
  have hs : HasDerivAt (fun t : ℝ=>Real.sin (a*t)) a 0 := by
    have H := (Real.hasDerivAt_sin (a*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul a)
    simpa only [mul_zero,Real.cos_zero,mul_one,one_mul,Function.comp_def,id_eq] using H
  have hc : HasDerivAt (fun t : ℝ=>Real.cos (a*t)) 0 0 := by
    have H := (Real.hasDerivAt_cos (a*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul a)
    simpa only [mul_zero,Real.sin_zero,neg_zero,zero_mul,Function.comp_def,id_eq] using H
  have H1 : HasDerivAt (fun t : ℝ=>Real.cos (a*t)*W.1 1-Real.sin (a*t)*W.1 2) (-(a*W.1 2)) 0 := by
    simpa only [zero_mul,zero_sub,Pi.sub_def] using (hc.mul_const (W.1 1)).sub (hs.mul_const (W.1 2))
  have H2 : HasDerivAt (fun t : ℝ=>Real.sin (a*t)*W.1 1+Real.cos (a*t)*W.1 2) 0 0 := by
    simpa only [h₁,mul_zero,zero_mul,zero_add,Pi.add_def] using (hs.mul_const (W.1 1)).add (hc.mul_const (W.1 2))
  have L : HasDerivAt (fun t=>(temporalQuietArcTransport c y W t).1)
      (((-(a * W.1 2)) • temporalQuietWidth).1) 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [temporalQuietArcTransport,temporalQuietWidth] using hasDerivAt_const (0:ℝ) (W.1 0)
    · simpa [temporalQuietArcTransport,temporalQuietWidth,actual_quiet_arc_phase_on_time_line,a]
        using H1
    · simpa [temporalQuietArcTransport,temporalQuietWidth,actual_quiet_arc_phase_on_time_line,a]
        using H2
    · simpa [temporalQuietArcTransport,temporalQuietWidth] using hasDerivAt_const (0:ℝ) (W.1 3)
    · simpa [temporalQuietArcTransport,temporalQuietWidth] using hasDerivAt_const (0:ℝ) (W.1 4)
  have C : HasDerivAt (fun t=>(temporalQuietArcTransport c y W t).2)
      (((-(a * W.1 2)) • temporalQuietWidth).2) 0 := by
    change HasDerivAt (fun _ : ℝ => W.2) ((-(a*W.1 2)) • (0:M3)) 0
    rw [smul_zero]
    exact hasDerivAt_const (0:ℝ) W.2
  exact L.prodMk C

theorem actual_quiet_arc_width_derivative_orthogonal (c : ChartParameters) (y : ℝ) (W E : Tangent)
    (hW : targetPair c.κ W temporalQuietWidth=0)
    (hE : targetPair c.κ E temporalQuietWidth=0) :
    targetPair c.κ (deriv (temporalQuietArcTransport c y W) 0) E=0 := by
  rw [(actual_quiet_arc_width_derivative c y W hW).deriv]
  have H : targetPair c.κ temporalQuietWidth E=0 := by
    rw [targetPair_symm]
    exact hE
  change targetLowering c.κ E (_ • temporalQuietWidth)=0
  rw [map_smul]
  change _ * targetPair c.κ temporalQuietWidth E = 0
  rw [H,mul_zero]

#print axioms actual_quiet_arc_phase_on_time_line
#print axioms actual_quiet_arc_width_derivative
#print axioms actual_quiet_arc_width_derivative_orthogonal
end
end SAQG.Sections.Gravity.MaterialGramConnection
