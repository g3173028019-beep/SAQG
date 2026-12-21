import Gravity.MaterialCKRingParity
import Gravity.QuietAnalyticMeridian

/-! Exact analytic middle-frame R0 (normalized by its own positive
off-block Gram norm) and its actual compensating height A0. The
nonvanishing uses the checked manuscript zZ row, not a new premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator ComplexConjugate
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic
open SAQG.Quantum.MaterialPhaseBounds
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticMeridian

private theorem E_analytic_seed (B : M3) (y : ℝ) : AnalyticAt ℝ (E B) y := by
  exact AnalyticAt.comp (f:=fun q : ℝ=>q • B)
    (NormedSpace.exp_analytic (𝕂:=ℝ) (y • B))
    (analyticAt_id.smul (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ=>B) y))

theorem original_actual_quiet_J_analytic (y : ℝ) : AnalyticAt ℝ J y := by
  unfold J Ad
  exact (((E_analytic_seed t3 y).mul
    (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ=>A) y)).mul
    ((E_analytic_seed t3 (-y)).comp analyticAt_id.neg))

private def signSecond : M3 := diagonal ![1,-1,1]
private theorem W_fixed_conjugate (y : ℝ) : W y=signSecond*J y*signSecond := by
  rw [actual_J_spinor]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [W,off,signSecond,Matrix.diagonal_mul,Matrix.mul_diagonal]

private theorem W_analytic (y : ℝ) : AnalyticAt ℝ W y := by
  rw [show W=(fun t=>signSecond*J t*signSecond) from funext W_fixed_conjugate]
  have hd : AnalyticAt ℝ (fun _ : ℝ=>signSecond) y := analyticAt_const
  exact (hd.mul (original_actual_quiet_J_analytic y)).mul hd

private theorem Zaxis_analytic (y : ℝ) : AnalyticAt ℝ Zaxis y := by
  have he (r : ℝ) : Zaxis r=(2:ℝ) • bracket t3 (J r) := by
    rw [actual_J_spinor,comm_t3_off,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,Zaxis,one_smul]
  rw [show Zaxis=(fun r=>(2:ℝ) • bracket t3 (J r)) from funext he]
  have h := original_actual_quiet_J_analytic y
  have hx : AnalyticAt ℝ (fun _ : ℝ=>t3) y := analyticAt_const
  have ht : AnalyticAt ℝ (fun _ : ℝ=>(2:ℝ)) y := analyticAt_const
  exact ht.smul ((hx.mul h).sub (h.mul hx))

private def weightedTrace (κ : ℝ) : M3→L[ℝ]ℝ :=
  (-κ) • (Complex.reCLM.comp (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap)

private theorem pair_analytic_seed {f g : ℝ→M3} {y : ℝ} (κ : ℝ)
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g y) :
    AnalyticAt ℝ (fun x=>pair κ (f x) (g x)) y :=
  ((weightedTrace κ).analyticAt _).comp (hf.mul hg)

private theorem bracket_analytic {f g : ℝ→M3} {y : ℝ}
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g y) :
    AnalyticAt ℝ (fun x=>bracket (f x) (g x)) y := (hf.mul hg).sub (hg.mul hf)

attribute [local irreducible] J W Zaxis pair normSq R0 rawR0 zW zZ

theorem original_source_R0_norm_arguments_positive (p : Reference) (hp : SourceRange p) (y : ℝ) :
    0<normSq p.κ (rawR0 (quietRefAt p y)) := by
  let q := quietRefAt p y
  have h : SourceRange q := original_quiet_ring_ref_range p hp y
  have hz : 0<(zZ q)^2 := sq_pos_of_ne_zero (checked_zZ_ne_zero q h)
  have hW : 0≤(zW q)^2 := sq_nonneg (zW q)
  have hd : 0<q.d^2 := pow_pos h.dpos 2
  have H : 0<q.d^2*((zZ q)^2+(zW q)^2) := mul_pos hd (add_pos_of_pos_of_nonneg hz hW)
  exact (rawR0_norm q h).symm ▸ H

theorem original_oriented_R0_analytic_on_entire_ring (p : Reference) (hp : SourceRange p) (y : ℝ) :
    AnalyticAt ℝ (fun x=>R0 (quietRefAt p x)) y := by
  have hK : AnalyticAt ℝ (fun _ : ℝ=>Kz p.k p.θ) y := analyticAt_const
  have hH := bracket_analytic hK (original_actual_quiet_J_analytic y)
  have hW : AnalyticAt ℝ (fun x=>zW (quietRefAt p x)) y := by
    unfold zW
    exact pair_analytic_seed p.κ hH (W_analytic y)
  have hZ : AnalyticAt ℝ (fun x=>zZ (quietRefAt p x)) y := by
    unfold zZ
    exact pair_analytic_seed p.κ hH (Zaxis_analytic y)
  have hR : AnalyticAt ℝ (fun x=>rawR0 (quietRefAt p x)) y := by
    unfold rawR0
    exact (hZ.smul (W_analytic y)).sub (hW.smul (Zaxis_analytic y))
  let c (x : ℝ) := normSq p.κ (rawR0 (quietRefAt p x))
  have hN : AnalyticAt ℝ c y := by
    unfold c normSq
    exact pair_analytic_seed p.κ hR hR
  have hh : 0<c y := original_source_R0_norm_arguments_positive p hp y
  have hS : AnalyticAt ℝ (fun x=>Real.sqrt (c x)) y :=
    AnalyticAt.comp (f:=c) (positive_sqrt_analytic (c y) hh) hN
  have hd : Real.sqrt (c y)≠0 := (Real.sqrt_pos.mpr hh).ne'
  have h1 : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)) y := analyticAt_const
  unfold R0
  exact (h1.div hS hd).smul hR

theorem original_R0_compensating_readout_analytic (p : Reference) (hp : SourceRange p) (y : ℝ) :
    AnalyticAt ℝ (fun x=>originA (quietRefAt p x)) y := by
  have h := pair_analytic_seed p.κ (bracket_analytic (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ=>t3) y)
    (original_actual_quiet_J_analytic y)) (original_oriented_R0_analytic_on_entire_ring p hp y)
  have eq : (fun x=>originA (quietRefAt p x)) = (fun x=>pair p.κ (bracket t3 (J x)) (R0 (quietRefAt p x))) := by
    funext x
    change pair p.κ (opVelocity J x) _=_
    have hx : opVelocity J x=bracket t3 (J x) := (actual_J_angular_derivative x).deriv
    rw [hx]
  rw [eq]
  exact h

#print axioms original_actual_quiet_J_analytic
#print axioms original_source_R0_norm_arguments_positive
#print axioms original_oriented_R0_analytic_on_entire_ring
#print axioms original_R0_compensating_readout_analytic
end SAQG.Sections.Gravity.MaterialGramConnection
