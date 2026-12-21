import Dynamics.MovingGapMeasuredTail
import Mathlib.Analysis.Real.Sqrt

/-! Quantitative §21 copying law at a fixed number of M^(-1/2) widths,
with the same measured support, stations, and positive model gap. -/
namespace SAQG.Full.Dynamics
open Set SAQG.Quantum
noncomputable section
set_option maxHeartbeats 950000

theorem actual_copy_window_square_and_energy_bounds {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S : SpectralPort ι) (M x x₀ a b d w z : ℝ)
    (hM : 1≤M) (hx : 0<x) (hw : 0<w)
    (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ i, d≤S.mass i^2)
    (hwidth : x₀-x=w/Real.sqrt M)
    (hK : pairCM M*(mixedExposureShearMeasure S x a b d hx.le hd hg).mu.real (Iic z) ≤
      M*guideWorkJ S.dynamics x₀ a b/(4*Real.pi)) :
    let U₀ := SAQG.Release.MixedKernelLog.ceilingMass S (x₀+a+b)
    let A₀ := pairCM 1*measuredGuideLoadMoment S.dynamics x₀ a b d hd (S.dynamics_gap d hg) 2
    let C := 8*U₀+(a*b/(16*Real.pi^2))/(A₀*w)
    z ≤ C*Real.sqrt M ∧ Real.sqrt z ≤ Real.sqrt C*Real.sqrt (Real.sqrt M) := by
  intro U₀ A₀ C
  let U := SAQG.Release.MixedKernelLog.ceilingMass S (x+a+b)
  let A := pairCM M*measuredGuideLoadMoment S.dynamics x₀ a b d hd (S.dynamics_gap d hg) 2
  have hm : 0<M := lt_of_lt_of_le (by norm_num) hM
  have hsm : 0<Real.sqrt M := Real.sqrt_pos.2 hm
  have h1 : 1≤Real.sqrt M := by
    simpa using Real.sqrt_le_sqrt hM
  have hxx : x<x₀ := by linarith [show 0<x₀-x by rw [hwidth]; exact div_pos hw hsm]
  have hAx : 0<A₀ := by
    let hg' := S.dynamics_gap d hg
    obtain ⟨e, he, hE⟩ := actual_guide_positive_gap_derivative S.dynamics 1 x₀ a b d
      (by norm_num) (hx.trans hxx) ha hb hd hg'
    have hD := actual_guide_positive_gap_derivative_exact S.dynamics 1 x₀ a b d
      (hx.trans hxx) ha hb hd hg'
    have he' : -A₀=e := by simpa only [A₀, hg', neg_mul] using hD.deriv.symm.trans hE.deriv
    linarith
  have hU₀ : 0<U₀ := by
    have s : 0≤∑ i, S.mass i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold U₀ SAQG.Release.MixedKernelLog.ceilingMass
    linarith
  have hU : U ≤ U₀ := by
    unfold U U₀ SAQG.Release.MixedKernelLog.ceilingMass
    linarith
  have eA : A = M*A₀ := by unfold A A₀ pairCM; ring
  let B := (a*b/(16*Real.pi^2))/(A₀*w)
  have hB : 0≤B := by unfold B; positivity
  have hC : 0≤C := by change 0≤8*U₀+B; positivity
  have H : z≤8*U₀+B*Real.sqrt M := by
    by_cases hz : 8*U<z
    · have H := physical_low_side_transfer_window S M x x₀ a b d z hx hxx hm ha hb hd hg hz hK
      change z < 4*U+(M*a*b/(16*Real.pi^2))/(A*(x₀-x)) at H
      rw [eA,hwidth] at H
      have e : (M*a*b/(16*Real.pi^2))/(M*A₀*(w/Real.sqrt M)) = B*Real.sqrt M := by
        unfold B
        field_simp [hm.ne',hsm.ne',hAx.ne',hw.ne',Real.pi_ne_zero]
      rw [e] at H
      linarith
    · exact (le_of_not_gt hz).trans (by linarith [mul_nonneg hB hsm.le])
  have H' : z≤C*Real.sqrt M := by
    change z≤(8*U₀+B)*Real.sqrt M
    rw [add_mul]
    linarith [mul_le_mul_of_nonneg_left h1 (show 0≤8*U₀ by positivity)]
  exact ⟨H',by simpa only [Real.sqrt_mul hC] using Real.sqrt_le_sqrt H'⟩

#print axioms actual_copy_window_square_and_energy_bounds
end
end SAQG.Full.Dynamics
