import Gravity.MaterialGramFieldChart
import Gravity.MaterialGramProjection

/-! The exact finite rows of §9 in the ordinary moving parameter chart.
This records the typed remaining bridge between a chosen target frame
and the thirteen offset columns, rather than using the frozen inverse
for unrelated moving data. -/

open Matrix Set Filter
open scoped Topology Matrix Matrix.Norms.Operator ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.constructorNameAsVariable false

/-- The thirteen slit offset directions for fixed ordinary base chart
position. Their actual target tangents are computed by differentiation. -/
def offsetBasis (j : Fin 13) : MovingInput := (0,fun i => if i=j then 1 else 0)

def actualOffsetTangent (p : ChartParameters) (q : MovingInput) (j : Fin 13) : Tangent :=
  targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (offsetBasis j) q

def movingGramBlock (p : ChartParameters) (q s : MovingInput)
    (dirs : Fin 3→MovingInput) : GramBlock :=
  Matrix.of fun i j => accelerationGramRows p.κ (movingLaboratory p) (movingU p) (movingInv p)
    q s dirs (actualOffsetTangent p q j) i

def movingRegistrationBlock (p : ChartParameters)
    (z : ℝ→MovingInput × MovingInput) (y : ℝ) : RegisterBlock :=
  Matrix.of fun i j => Fin.cases
    (covectorP (movingActualMark p) (z y) (offsetBasis j))
    (fun _ => covectorQ (movingActualMark p) z y (offsetBasis j)) i


/-- Every actual ten-row Gram coefficient is analytic in the moving
point when the four distinguished direction vectors are held fixed. -/
theorem movingGramBlock_entry_analytic (p : ChartParameters) {q : MovingInput}
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (s : MovingInput) (dirs : Fin 3→MovingInput) (i : Fin 10) (j : Fin 13) :
    AnalyticAt ℝ (fun u => movingGramBlock p u s dirs i j) q := by
  have hW : AnalyticTangent (fun z => actualOffsetTangent p z j) q :=
    targetVelocity_analytic h.lab h.compact h.inverse (offsetBasis j)
  have ht (w : MovingInput) :
      AnalyticTangent (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) w) q :=
    targetVelocity_analytic h.lab h.compact h.inverse w
  have hb (u v : MovingInput) :
      AnalyticTangent (secondForm (movingLaboratory p) (movingU p) (movingInv p) u v) q :=
    secondForm_analytic h.lab h.compact h.inverse u v
  refine Fin.addCases (m:=4) (n:=6) (motive:=fun i=>AnalyticAt ℝ (fun u => movingGramBlock p u s dirs i j) q) ?_ ?_ i
  · intro i
    refine Fin.cases ?_ ?_ i
    · simp only [movingGramBlock,Matrix.of_apply,accelerationGramRows,Fin.addCases_left,Fin.cases_zero]
      exact targetPair_analytic p.κ hW (ht s)
    · intro k
      simp only [movingGramBlock,Matrix.of_apply,accelerationGramRows,Fin.addCases_left,Fin.cases_succ]
      exact targetPair_analytic p.κ hW (ht (dirs k))
  · intro k
    simp only [movingGramBlock,Matrix.of_apply,accelerationGramRows,Fin.addCases_right]
    exact (analyticAt_const : AnalyticAt ℝ (fun _ : MovingInput => (2:ℝ)) q).mul
      (targetPair_analytic p.κ hW (hb (dirs (threeSpatialPairs k).1)
        (dirs (threeSpatialPairs k).2)))

theorem movingGramBlock_continuousAt (p : ChartParameters) {q : MovingInput}
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (s : MovingInput) (dirs : Fin 3→MovingInput) :
    ContinuousAt (fun u => movingGramBlock p u s dirs) q :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
    (movingGramBlock_entry_analytic p h s dirs i j).continuousAt

private theorem angular_mark_covectors_analytic (p : ChartParameters)
    (z : ℝ→MovingInput × MovingInput) (y : ℝ) (hz : AnalyticAt ℝ z y)
    (hM : AnalyticAt ℝ (movingActualMark p) (z y)) :
    AnalyticAt ℝ (fun a => covectorP (movingActualMark p) (z a)) y ∧
    AnalyticAt ℝ (fun a => covectorQ (movingActualMark p) z a) y := by
  let pre (v : MovingInput→L[ℝ] (MovingInput × MovingInput)) :
      ((MovingInput × MovingInput)→L[ℝ]ℝ)→L[ℝ](MovingInput→L[ℝ]ℝ) :=
    (ContinuousLinearMap.compL ℝ MovingInput (MovingInput × MovingInput) ℝ).flip v
  have hp : AnalyticAt ℝ (fun a => covectorP (movingActualMark p) (z a)) y :=
    ((pre (ContinuousLinearMap.inr ℝ MovingInput MovingInput)).analyticAt _).comp (hM.fderiv.comp hz)
  have hs : AnalyticAt ℝ (fun a => covectorS (movingActualMark p) (z a)) y :=
    ((pre (ContinuousLinearMap.inl ℝ MovingInput MovingInput)).analyticAt _).comp (hM.fderiv.comp hz)
  exact ⟨hp,hs.sub hp.deriv⟩

theorem movingRegistrationBlock_entry_analytic (p : ChartParameters)
    (z : ℝ→MovingInput × MovingInput) (y : ℝ) (hz : AnalyticAt ℝ z y)
    (hM : AnalyticAt ℝ (movingActualMark p) (z y)) (i : Fin 2) (j : Fin 13) :
    AnalyticAt ℝ (fun a => movingRegistrationBlock p z a i j) y := by
  let ev : (MovingInput→L[ℝ]ℝ)→L[ℝ]ℝ :=
    ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) (offsetBasis j)
  have ⟨hp,hq⟩ := angular_mark_covectors_analytic p z y hz hM
  fin_cases i
  · exact (ev.analyticAt _).comp hp
  · exact (ev.analyticAt _).comp hq

theorem movingRegistrationBlock_continuousAt (p : ChartParameters)
    (z : ℝ→MovingInput × MovingInput) (y : ℝ) (hz : AnalyticAt ℝ z y)
    (hM : AnalyticAt ℝ (movingActualMark p) (z y)) :
    ContinuousAt (movingRegistrationBlock p z) y :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
    (movingRegistrationBlock_entry_analytic p z y hz hM i j).continuousAt

/-- Directly applies the projection to the literal computed Gram and
registration rows of the moving chart; the two reference minors are
named conditions on these exact rows. -/
theorem moving_corrected_registration_near (p : ChartParameters)
    {J : Type*} [TopologicalSpace J] {x : J}
    (q s : J→MovingInput) (dirs : J→Fin 3→MovingInput)
    (z : J→ℝ→MovingInput × MovingInput) (y : J→ℝ)
    (K : J→GramControls) (S : J→SeedColumns)
    (hg : ContinuousAt (fun a => movingGramBlock p (q a) (s a) (dirs a)) x)
    (hr : ContinuousAt (fun a => movingRegistrationBlock p (z a) (y a)) x)
    (hk : ContinuousAt K x) (hs : ContinuousAt S x)
    (hg0 : (movingGramBlock p (q x) (s x) (dirs x)*K x).det≠0)
    (hr0 : (seedReadings (movingGramBlock p (q x) (s x) (dirs x)) (K x)
      (movingRegistrationBlock p (z x) (y x)) (S x)).det≠0) :
    let g := fun a => movingGramBlock p (q a) (s a) (dirs a)
    let r := fun a => movingRegistrationBlock p (z a) (y a)
    let E := fun a => correctedKernelPair (g a) (K a) (r a) (S a)
    ContinuousAt E x ∧ ∀ᶠ a in 𝓝 x, g a*E a=0 ∧ r a*E a=1 :=
  corrected_pair_near_actual_reference hg hk hr hs hg0 hr0


/-- Along the actual analytic angular chart, continuity of the two
moving row blocks is derived from the literal analytic field and mark.
Only the actual finite reference minor data remain. -/
theorem moving_corrected_registration_along (p : ChartParameters)
    (z : ℝ→MovingInput × MovingInput) (y : ℝ) (s : MovingInput)
    (dirs : Fin 3→MovingInput) (K : ℝ→GramControls) (S : ℝ→SeedColumns)
    (hz : AnalyticAt ℝ z y) (hF : AnalyticAt ℝ (movingActualField p) (z y).1)
    (hM : AnalyticAt ℝ (movingActualMark p) (z y))
    (hk : ContinuousAt K y) (hs : ContinuousAt S y)
    (hg0 : (movingGramBlock p (z y).1 s dirs*K y).det≠0)
    (hr0 : (seedReadings (movingGramBlock p (z y).1 s dirs) (K y)
      (movingRegistrationBlock p z y) (S y)).det≠0) :
    let g := fun a => movingGramBlock p (z a).1 s dirs
    let r := movingRegistrationBlock p z
    let E := fun a => correctedKernelPair (g a) (K a) (r a) (S a)
    ContinuousAt E y ∧ ∀ᶠ a in 𝓝 y, g a*E a=0 ∧ r a*E a=1 := by
  have hQ : ContinuousAt (fun a => (z a).1) y := hz.continuousAt.fst
  have hg : ContinuousAt (fun a => movingGramBlock p (z a).1 s dirs) y :=
    ContinuousAt.comp (f:=fun a : ℝ => (z a).1)
      (movingGramBlock_continuousAt p (actual_moving_full_target_analytic p hF) s dirs) hQ
  exact corrected_pair_near_actual_reference hg hk
    (movingRegistrationBlock_continuousAt p z y hz hM) hs hg0 hr0

#print axioms moving_corrected_registration_along
#print axioms movingGramBlock_entry_analytic
#print axioms movingRegistrationBlock_entry_analytic
#print axioms movingGramBlock_continuousAt
#print axioms movingRegistrationBlock_continuousAt
#print axioms moving_corrected_registration_near

end
end SAQG.Sections.Gravity.MaterialGramConnection

