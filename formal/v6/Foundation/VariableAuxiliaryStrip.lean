import Foundation.VariableFaceVariation
import Foundation.JoinedGaussDefect
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! True varying Lorentzian auxiliary metric in the compact Polyakov
source, and its attachment to the previously verified joined strip
Gauss law. The auxiliary metric is held fixed in compact variations;
its spatial/time derivatives in the source are not set to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

noncomputable def sym2RealMatrix (s : Sym2 ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![s.tt,s.ts;s.ts,s.ss]

noncomputable def auxiliaryInverse (γ : Sym2 ℝ) : Sym2 ℝ :=
  ⟨γ.ss/γ.det,-γ.ts/γ.det,γ.tt/γ.det⟩

theorem auxiliaryInverse_matrix (γ : Sym2 ℝ) (h : γ.det ≠ 0) :
    sym2RealMatrix γ * sym2RealMatrix (auxiliaryInverse γ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sym2RealMatrix,auxiliaryInverse,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.one_apply,Matrix.vecMul,dotProduct] <;>
    field_simp [h] <;> unfold SAQG.Foundation.Sym2.det <;> ring

noncomputable def auxKineticValues (T κ : ℝ) (γ : Sym2 ℝ) : Sym2 ℝ :=
  let w := (-T*κ)*Real.sqrt (-γ.det)
  ⟨w*(auxiliaryInverse γ).tt,w*(auxiliaryInverse γ).ts,w*(auxiliaryInverse γ).ss⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The source's actual c^{ab} = −T κ sqrt(−det γ) γ^{ab}. The
positivity domain regularity of the inverse and root are supplied by
the same Lorentzian determinant, not independent hypotheses. -/
noncomputable def auxiliaryCompactCoefficients (T κ : ℝ)
    (γ : C1FaceCoefficients E) (hγ : ∀ x, (γ.form x).det < 0) : C1FaceCoefficients E := by
  let D := fun x => (γ.form x).det
  have hD : ContDiff ℝ 1 D :=
    (γ.tt_smooth.mul γ.ss_smooth).sub (γ.ts_smooth.mul γ.ts_smooth)
  have hDn (x : E) : D x ≠ 0 := (hγ x).ne
  have hS : ContDiff ℝ 1 (fun x => Real.sqrt (-D x)) :=
    hD.neg.sqrt (fun x => neg_ne_zero.mpr (hDn x))
  have hW : ContDiff ℝ 1 (fun x => (-T*κ)*Real.sqrt (-D x)) := contDiff_const.mul hS
  exact ⟨fun x => auxKineticValues T κ (γ.form x),
    hW.mul (γ.ss_smooth.div hD hDn),hW.mul (γ.ts_smooth.neg.div hD hDn),
    hW.mul (γ.tt_smooth.div hD hDn)⟩

noncomputable def actualVariableStripDensity (U : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (C : C1FaceCoefficients StripPoint) (w : ℝ) : StripPoint → Mat3 :=
  variableLocalFaceCharge U A C w stripTime stripSpace

noncomputable def actualVariableStripFlux (U : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (C : C1FaceCoefficients StripPoint) (w : ℝ) : StripPoint → Mat3 :=
  variableLocalFaceCharge U A C.swap (-w) stripSpace stripTime

theorem variableActualStripCovDiv_zero (U : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (C : C1FaceCoefficients StripPoint) (w : ℝ) (x : StripPoint)
    (ha : DifferentiableAt ℝ (fun y => A y stripTime) x)
    (hb : DifferentiableAt ℝ (fun y => A y stripSpace) x)
    (hE : variableCompactFieldCoefficient U A C w x stripTime stripSpace = 0) :
    stripCovariantDiv A (actualVariableStripDensity U A C w)
      (actualVariableStripFlux U A C w) x = 0 :=
  variableLocalConnection_conserved_onShell U A C w x stripTime stripSpace ha hb hE

/-- Specialize the joined-charge calculus to the true gauged WZ and
variable auxiliary kinetic source. The field equation and actual
registration/transport remain explicit inputs; no source law for
junction exchange is silently supplied. -/
noncomputable def actualOnShellVariableJoinedColorStrip (K : ℝ → Mat3)
    (U G : SmoothSU3 StripPoint) (A : ChartConnection StripPoint)
    (C : C1FaceCoefficients StripPoint) (w l r : ℝ)
    (hlr : l ≤ r) (hρ : ContDiff ℝ 1 (actualVariableStripDensity U A C w))
    (hj : ContDiff ℝ 1 (actualVariableStripFlux U A C w))
    (hA : Continuous (fun x => A x stripTime)) (hg : IsSpatialParallelFrame G A l r)
    (leftMeets rightMeets : Bool)
    (hL : leftMeets = true → ∀ t, gaugeConnection G A (t,l) stripTime = K t)
    (hR : rightMeets = true → ∀ t, gaugeConnection G A (t,r) stripTime = K t)
    (hat : ∀ t s, s ∈ Icc l r → DifferentiableAt ℝ (fun x => A x stripTime) (t,s))
    (has : ∀ t s, s ∈ Icc l r → DifferentiableAt ℝ (fun x => A x stripSpace) (t,s))
    (hE : ∀ t s, s ∈ Icc l r →
      variableCompactFieldCoefficient U A C w (t,s) stripTime stripSpace = 0) :
    JoinedColorStrip K where
  left := l
  right := r
  width := hlr
  ρ := actualVariableStripDensity U A C w
  j := actualVariableStripFlux U A C w
  ρsmooth := hρ
  jsmooth := hj
  A := A
  AtContinuous := hA
  frame := G
  parallel := hg
  sourceConserved t s hs := variableActualStripCovDiv_zero U A C w (t,s)
    (hat t s hs) (has t s hs) (hE t s hs)
  leftMeets := leftMeets
  rightMeets := rightMeets
  leftTimeGauge := hL
  rightTimeGauge := hR

end SAQG.Foundation.WessZumino
