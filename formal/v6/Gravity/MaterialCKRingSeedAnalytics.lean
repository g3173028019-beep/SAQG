import Gravity.MaterialCKRingPhysicalSeeds
import Gravity.MaterialCKRingNormalAnalytic

/-! Actual analytic seed sections on the entire registered circle.
Reference choice is fixed along other coordinates by body/laboratory
trivialization. No nonzero rank or local field existence is inferred. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1380000
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialPhaseBounds
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.MaterialTwelveRows (Vector meridianVector slipVector phaseVector slip_transport SourceRange B0)
open SAQG.Sections.Gravity.QuietMaterialReference

private structure AnalyticNative (v : ℝ→Vector) (y : ℝ) : Prop where
  t : AnalyticAt ℝ (fun x=>(v x).time) y
  l : AnalyticAt ℝ (fun x=>(v x).longitudinal) y
  r : AnalyticAt ℝ (fun x=>(v x).radial) y
  a : AnalyticAt ℝ (fun x=>(v x).azimuthal) y
  n : AnalyticAt ℝ (fun x=>(v x).arcNormal) y
  c : AnalyticAt ℝ (fun x=>(v x).compact) y

private theorem native_analytic_add {u v : ℝ→Vector} {x : ℝ}
    (hu : AnalyticNative u x) (hv : AnalyticNative v x) :
    AnalyticNative (fun q=>addV (u q) (v q)) x :=
  ⟨hu.t.add hv.t,hu.l.add hv.l,hu.r.add hv.r,hu.a.add hv.a,hu.n.add hv.n,hu.c.add hv.c⟩

private theorem native_analytic_smul {u : ℝ→Vector} {r : ℝ→ℝ} {x : ℝ}
    (hr : AnalyticAt ℝ r x) (hu : AnalyticNative u x) :
    AnalyticNative (fun q=>smulV (r q) (u q)) x :=
  ⟨hr.mul hu.t,hr.mul hu.l,hr.mul hu.r,hr.mul hu.a,hr.mul hu.n,hr.smul hu.c⟩

private theorem phase_seed_analytic (p : Reference) (x : ℝ) :
    AnalyticNative (fun q=>phaseVector (quietRefAt p q)) x := by
  refine ⟨analyticAt_const,analyticAt_const,analyticAt_const,analyticAt_const,analyticAt_const,?_⟩
  change AnalyticAt ℝ (fun _ : ℝ=>normalizedPhaseCurrent p.d p.κ p.θ) x
  exact analyticAt_const

private theorem slip_seed_analytic (p : Reference) (x : ℝ) :
    AnalyticNative (fun q=>slipVector (quietRefAt p q)) x := by
  have hB : AnalyticAt ℝ (fun _ : ℝ=>(2/B0 p:ℝ)) x := analyticAt_const
  refine ⟨analyticAt_const,analyticAt_const,analyticAt_const,hB,analyticAt_const,?_⟩
  have h : (fun q=>(slipVector (quietRefAt p q)).compact)=(fun q=>(-2/p.d^2:ℝ) • J q) := by
    funext q
    exact slip_transport (quietRefAt p q)
  rw [h]
  have hscale : AnalyticAt ℝ (fun _ : ℝ=>(-2/p.d^2:ℝ)) x := analyticAt_const
  exact hscale.smul (original_actual_quiet_J_analytic x)

attribute [local irreducible] R0 T0 Kz normalizedPhaseCurrent

private theorem compensated_seed_analytic (p : Reference) (hp : SourceRange p) (x : ℝ) :
    AnalyticNative (fun q=>E3 (quietRefAt p q)) x := by
  have h := original_R0_compensating_readout_analytic p hp x
  have hB : AnalyticAt ℝ (fun q=>compensatingB (quietRefAt p q)) x := by
    unfold compensatingB
    exact h.div_const (c:=B0 p)
  have hf : AnalyticAt ℝ (fun q=>compensatingf (quietRefAt p q)) x := by
    unfold compensatingf
    exact ((analyticAt_const : AnalyticAt ℝ (fun _ : ℝ=>-p.d) x).mul h).div_const (c:=(B0 p)^2)
  have hQ : AnalyticAt ℝ (fun q=>-H0Q (quietRefAt p q)) x := by
    unfold H0Q
    exact (((analyticAt_const : AnalyticAt ℝ (fun _ : ℝ=>p.S0^2) x).mul h).div_const (c:=(B0 p)^2)).neg
  have hL : AnalyticAt ℝ (fun _ : ℝ=>-p.a*meridianFsRate) x := analyticAt_const
  have hF : AnalyticAt ℝ (fun _ : ℝ=>-meridianFsRate) x := analyticAt_const
  have hK : AnalyticAt ℝ (fun _ : ℝ=>shearRate p.a p.b) x := analyticAt_const
  have hT₀ : AnalyticAt ℝ (fun _ : ℝ=>T0 p.κ) x := analyticAt_const
  have hKz : AnalyticAt ℝ (fun _ : ℝ=>Kz p.k p.θ) x := analyticAt_const
  let V (q : ℝ) : Vector :=
    ⟨0,(-p.a*meridianFsRate)*compensatingf (quietRefAt p q),
      compensatingB (quietRefAt p q),0,0,
      (-meridianFsRate*compensatingf (quietRefAt p q)) • T0 p.κ+
        (shearRate p.a p.b*compensatingf (quietRefAt p q)) • Kz p.k p.θ⟩
  have hmer : AnalyticNative (fun q=>meridianVector (quietRefAt p q)
    (compensatingB (quietRefAt p q)) (compensatingf (quietRefAt p q))) x := by
    change AnalyticNative V x
    have hC₁ : AnalyticAt ℝ
        (fun q : ℝ=>(-meridianFsRate*compensatingf (quietRefAt p q)) • T0 p.κ) x :=
      (hF.mul hf).smul hT₀
    have hC₂ : AnalyticAt ℝ
        (fun q : ℝ=>(shearRate p.a p.b*compensatingf (quietRefAt p q)) • Kz p.k p.θ) x :=
      (hK.mul hf).smul hKz
    exact ⟨analyticAt_const,hL.mul hf,hB,analyticAt_const,analyticAt_const,hC₁.add hC₂⟩
  have hR : AnalyticNative (fun q=>⟨0,0,0,0,0,R0 (quietRefAt p q)⟩) x :=
    ⟨analyticAt_const,analyticAt_const,analyticAt_const,analyticAt_const,analyticAt_const,
      original_oriented_R0_analytic_on_entire_ring p hp x⟩
  unfold E3 H0
  exact native_analytic_add (native_analytic_add hmer hR) (native_analytic_smul hQ (phase_seed_analytic p x))

private theorem analytic_native_to_actual (η θ : ℝ) {v : ℝ→Vector} {y : ℝ}
    (h : AnalyticNative v y) : AnalyticTangent (fun q=>quietNativeToActual η q θ (v q)) y := by
  have hC : AnalyticAt ℝ (fun _ : ℝ=>Real.cosh η) y := analyticAt_const
  have hS : AnalyticAt ℝ (fun _ : ℝ=>Real.sinh η) y := analyticAt_const
  have hG : AnalyticAt ℝ (fun _ : ℝ=>G 0 θ 0) y := analyticAt_const
  have hGi : AnalyticAt ℝ (fun _ : ℝ=>GInv 0 θ 0) y := analyticAt_const
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i
    · exact (hC.mul h.t).add (hS.mul h.l)
    · exact h.n
    · exact (hS.mul h.t).add (hC.mul h.l)
    · exact (h.r.mul Real.analyticAt_cos).sub (h.a.mul Real.analyticAt_sin)
    · exact (h.r.mul Real.analyticAt_sin).add (h.a.mul Real.analyticAt_cos)
  · exact (hGi.mul h.c).mul hG

theorem original_all_quiet_physical_seeds_analytic
    (p : Reference) (hp : SourceRange p) (i : Fin 3) (y : ℝ) :
    AnalyticTangent (quietPhysicalSeed p i) y := by
  fin_cases i
  · exact analytic_native_to_actual p.η p.θ (slip_seed_analytic p y)
  · exact analytic_native_to_actual p.η p.θ (phase_seed_analytic p y)
  · exact analytic_native_to_actual p.η p.θ (compensated_seed_analytic p hp y)

#print axioms original_all_quiet_physical_seeds_analytic
end SAQG.Sections.Gravity.MaterialGramConnection
