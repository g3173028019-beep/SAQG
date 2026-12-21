import Gravity.MaterialCKFiniteNormalForm
import Gravity.MaterialAnalyticConnectionDecode

/-! Analytic inversion of the finite actual extension rows, separate
from the proof that their literal moving determinant is nonzero.
This consumes entry analyticity of the native row table and forcing;
it does not state or assume PDE existence. -/
open Matrix Filter
open scoped Matrix Matrix.Norms.Operator Topology BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section
set_option maxHeartbeats 1000000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem finite_analytic_mulvec_solve {n : Type*} [Fintype n] [DecidableEq n]
    {M : X→Matrix n n ℝ} {R : X→(n→ℝ)}
    (hM : AnalyticRows M x) (hd : (M x).det≠0)
    (hR : ∀ i, AnalyticAt ℝ (fun q => R q i) x) :
    AnalyticAt ℝ (fun q => (M q)⁻¹ *ᵥ R q) x := by
  have hI := hM.nonsing_inv hd
  apply AnalyticAt.pi
  intro i
  simp only [Matrix.mulVec,dotProduct]
  exact Finset.analyticAt_fun_sum Finset.univ fun j _ => (hI i j).mul (hR j)

/-- If the actual row table and known right-hand side are analytic in
their lower jets and prescribed forcing, inversion and conversion to
the ordinary source acceleration preserve analyticity. -/
theorem analytic_ordinary_CK_near_nonsingular (p : ChartParameters)
    (jets : X→LowerCKJet) (g : X→CKForcing) (W : X→Tangent)
    (hrows : AnalyticRows (fun q => analyticCKMatrix p (jets q) (W q)) x)
    (hR : ∀ i, AnalyticAt ℝ (fun q => analyticCKRHS p (jets q) (g q) i) x)
    (hm : (analyticCKMatrix p (jets x) (W x)).det≠0)
    (hF : AnalyticFieldAt (movingLaboratory p)
      (MaterialMarkRemainder.movingU p) (MaterialMarkRemainder.movingInv p) (jets x).point)
    (hD : (offsetDecodedMatrix p (jets x).point).det≠0)
    (hq : AnalyticAt ℝ (fun q => (jets q).point) x)
    (hv : AnalyticAt ℝ (fun q => (jets q).sRate) x) :
    AnalyticAt ℝ (fun q => solvedOrdinaryCK p (jets q) (g q) (W q)) x := by
  let f : X→FieldOffsets := fun q => solvedCovariantCK p (jets q) (g q) (W q)
  have hf : AnalyticAt ℝ f x := finite_analytic_mulvec_solve hrows hm hR
  have ht : AnalyticAt ℝ (fun q => offsetDirection (f q)) x :=
    (analyticAt_const : AnalyticAt ℝ (fun _ : X => (0:Spacetime)) x).prod hf
  let B : MovingInput×MovingInput→MovingInput :=
    fun a => decodedConnectionCorrection p a.1 a.2
  have hΓ : AnalyticAt ℝ B ((jets x).point,(jets x).sRate) :=
    analytic_decodedConnectionCorrection p _ _ hF hD
  let j : X→MovingInput×MovingInput := fun q => ((jets q).point,(jets q).sRate)
  have hj : AnalyticAt ℝ j x := hq.prod hv
  exact ht.sub (AnalyticAt.comp (f:=j) hΓ hj)

#print axioms analytic_ordinary_CK_near_nonsingular
end
end SAQG.Sections.Gravity.MaterialGramConnection

