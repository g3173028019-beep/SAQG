import Gravity.MaterialCKJetOrder

/-! Actual analytic dependence of covariant first/second target data on
moving coordinate and direction arguments, and of P/Q/remainder on
lower angular jets only. -/
open Filter Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 1200
variable {H E F' : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {h : H}

private theorem evalAt {L : H→E→L[ℝ]F'} {v : H→E}
    (hL : AnalyticAt ℝ L h) (hv : AnalyticAt ℝ v h) :
    AnalyticAt ℝ (fun a => L a (v a)) h := by
  have hh : AnalyticAt ℝ (fun a : (E→L[ℝ]F')×E => a.1 a.2) (L h,v h) :=
    (isBoundedBilinearMap_apply (𝕜:=ℝ) (E:=E) (F:=F')).toContinuousLinearMap.analyticAt_bilinear (L h,v h)
  exact AnalyticAt.comp (f:=fun a => (L a,v a)) hh (hL.prod hv)

private theorem analytic_register_covectors {M : E×E→ℝ} {z : E×E}
    (hM : AnalyticAt ℝ M z) :
    AnalyticAt ℝ (covectorP M) z ∧ AnalyticAt ℝ (covectorS M) z := by
  let pre (v : E→L[ℝ] (E×E)) : ((E×E)→L[ℝ]ℝ)→L[ℝ](E→L[ℝ]ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E×E) ℝ).flip v
  exact ⟨((pre (ContinuousLinearMap.inr ℝ E E)).analyticAt _).comp hM.fderiv,
    ((pre (ContinuousLinearMap.inl ℝ E E)).analyticAt _).comp hM.fderiv⟩

theorem analytic_angular_P {M : E×E→ℝ} {j : H→LowerAngularJet E}
    (hM : AnalyticAt ℝ M ((j h).q,(j h).qy))
    (hq : AnalyticAt ℝ (fun a => (j a).q) h)
    (hy : AnalyticAt ℝ (fun a => (j a).qy) h) :
    AnalyticAt ℝ (fun a => covectorP M ((j a).q,(j a).qy)) h := by
  let z : H→E×E := fun a => ((j a).q,(j a).qy)
  have hP : AnalyticAt ℝ (covectorP M) (z h) := (analytic_register_covectors hM).1
  exact hP.comp (hq.prod hy)

theorem analytic_lower_angular_Q {M : E×E→ℝ} {j : H→LowerAngularJet E}
    (hM : AnalyticAt ℝ M ((j h).q,(j h).qy))
    (hq : AnalyticAt ℝ (fun a => (j a).q) h)
    (hy : AnalyticAt ℝ (fun a => (j a).qy) h)
    (hyy : AnalyticAt ℝ (fun a => (j a).qyy) h) :
    AnalyticAt ℝ (fun a => localJetQ M (j a)) h := by
  let z : H→E×E := fun a => ((j a).q,(j a).qy)
  have hS : AnalyticAt ℝ (covectorS M) (z h) := (analytic_register_covectors hM).2
  have hP : AnalyticAt ℝ (covectorP M) (z h) := (analytic_register_covectors hM).1
  exact (hS.comp (hq.prod hy)).sub (evalAt (hP.fderiv.comp (hq.prod hy)) (hy.prod hyy))

theorem analytic_lower_angular_remainder [CompleteSpace E] {M : E×E→ℝ} {Γ : E×E→E} {j : H→LowerAngularJet E}
    (hM : AnalyticAt ℝ M ((j h).q,(j h).qy))
    (hΓ : AnalyticAt ℝ Γ ((j h).q,(j h).qs))
    (hq : AnalyticAt ℝ (fun a => (j a).q) h)
    (hy : AnalyticAt ℝ (fun a => (j a).qy) h)
    (hs : AnalyticAt ℝ (fun a => (j a).qs) h)
    (hsy : AnalyticAt ℝ (fun a => (j a).qsy) h) :
    AnalyticAt ℝ (fun a => localJetRemainder M Γ (j a)) h := by
  let z : H→E×E := fun a => ((j a).q,(j a).qy)
  let w : H→E×E := fun a => ((j a).q,(j a).qs)
  have hz : AnalyticAt ℝ z h := hq.prod hy
  have hw : AnalyticAt ℝ w h := hq.prod hs
  obtain ⟨hP,hS⟩ := analytic_register_covectors hM
  have hDD : AnalyticAt ℝ (fun a => fderiv ℝ (fderiv ℝ M) (z a)) h :=
    AnalyticAt.comp (f:=z) hM.fderiv.fderiv hz
  have hv : AnalyticAt ℝ (fun a => ((j a).qs,(j a).qsy)) h := hs.prod hsy
  have hD := evalAt (evalAt hDD hv) hv
  have hSg := evalAt (AnalyticAt.comp (f:=z) hS hz) (AnalyticAt.comp (f:=w) hΓ hw)
  have hDΓ : AnalyticAt ℝ (fun a => fderiv ℝ Γ (w a)) h :=
    AnalyticAt.comp (f:=w) hΓ.fderiv hw
  have hPg := evalAt (AnalyticAt.comp (f:=z) hP hz) (evalAt hDΓ (hy.prod hsy))
  exact (hD.sub hSg).sub hPg

#print axioms analytic_lower_angular_remainder
#print axioms analytic_angular_P
#print axioms analytic_lower_angular_Q
end
end SAQG.Sections.Gravity.MaterialGramConnection

