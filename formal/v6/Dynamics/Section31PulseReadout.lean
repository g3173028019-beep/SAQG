import Dynamics.Section31ActualSettledMass
import Dynamics.Section31GaussPulse

/-! Original §31.4 odd measured drive and same-window pulse
normalizations. No actuator dynamics or calibration is inferred. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedChart
open Set Filter MeasureTheory Section16PoleOnset
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

/-- Isolated graph on one guide lacks the two-packet Gauss cross term. -/
theorem separated_packet_graph_odd_term_zero (p a q b : ℝ) :
    nullGraphGaussScalar p 0 a 0=0 ∧ nullGraphGaussScalar 0 q 0 b=0 := by
  rw [null_graph_gauss_exact p 0 a 0 (by simp),null_graph_gauss_exact 0 q 0 b (by simp)]
  simp

def oddMeasuredLineForcing (Bline : ℝ→ℝ) (x n f₁ g₁ f₂ g₂ ε : ℝ) : ℝ :=
  n*deriv Bline x *
    ((nullGraphGaussScalar (ε*f₁) (ε*g₁) (ε*f₂) (ε*g₂)-
        nullGraphGaussScalar (-ε*f₁) (ε*g₁) (-ε*f₂) (ε*g₂))/(2*ε^2))

/-- The line coefficient is the derivative of the supplied measured
coefficient function, not inferred from a restoring-force model. -/
theorem original_odd_measured_line_forcing (Bline : ℝ→ℝ)
    (x n Bprime f₁ g₁ f₂ g₂ : ℝ) (D : HasDerivAt Bline Bprime x) :
    Tendsto (oddMeasuredLineForcing Bline x n f₁ g₁ f₂ g₂)
      (𝓝[≠] (0:ℝ)) (𝓝 (-2*n*Bprime*f₂*g₂)) := by
  unfold oddMeasuredLineForcing
  rw [D.deriv]
  convert tendsto_const_nhds.mul (null_graph_gauss_odd_overlap_limit f₁ g₁ f₂ g₂) using 1
  ring

/-- The common additive background cancels in a difference and a
common gain cancels in a quotient of nonzero (offset-free) readings. -/
theorem calibrated_band_offset_and_gain (g b P₁ P₂ : ℝ) (G : g≠0) :
    (g*P₁+b)-(g*P₂+b)=g*(P₁-P₂) ∧
      (g*P₁)/(g*P₂)=P₁/P₂ := by
  exact ⟨by ring,mul_div_mul_left _ _ G⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- For a fixed invariant in the common open window, all three actual
isolated absorption curves have the printed pulse response, with the
pair's pulse equal to the mass-weight function of the settled test. -/
theorem original_same_body_interior_pulse_choices
    (S : SpectralPort ι) (B : BaseFirstTwo S) (M x a b δ s : ℝ)
    (M0 : 0<M) (X : 0<x) (A : 0<a) (B₀ : 0<b)
    (D : 0<δ) (G : ∀ i, δ≤S.mass i^2) (hv : ∀ i,0<S.w i)
    (hDist : Function.Injective (baseGap S))
    (W : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X.le))
    (N : ∀ᶠ t in 𝓝 x, firstWindowScanOpen S B a b s t) :
    let m := lowest S x
    let r := actualMatterSlope S B x
    let v := matterVelocity s m
    let normalize := fun f : ℝ→ℝ => -16*Real.pi/(M*s*v)*(deriv f x/r)
    let pair := fun t=>actualHeldPairDensity S M t a b s
    let dark := bareComplianceReadout S a b δ s D G
    let bright := barePoleReadout S M a b s A.le B₀.le
    normalize dark=0 ∧ normalize pair=settledMassPulse S B s m ∧
      0<normalize pair ∧ normalize pair<1 ∧ normalize bright=1 := by
  intro m r v normalize pair dark bright
  have m0 : 0<m := by
    unfold m
    rw [lowest_eq S x X.le]
    exact (loadedPort S x X.le).positive _
  have S0 : 0<s := by linarith [W.1]
  have v0 : 0<v := matterVelocity_pos s m S0 W.1
  have r0 : 0<r := (actual_rank_one_matter_curvature S B x X hv hDist).1
  have EC : dark =ᶠ[𝓝 x] fun _=>0 := by
    filter_upwards [N] with t ⟨X',W'⟩
    exact (actual_compliance_dark_poles_bright_in_window S B M t a b δ s X'.le A B₀ D G W').1
  have EP : bright =ᶠ[𝓝 x] fun t=>M*phi s (lowest S t) := by
    filter_upwards [N] with t ⟨X',W'⟩
    change (if H : 0≤t then poleTraceDensity S M t a b H A.le B₀.le s else 0)=_
    rw [dite_eq_left X'.le]
    exact (actual_compliance_dark_poles_bright_in_window S B M t a b δ s X'.le A B₀ D G W').2
  have DC := (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq EC
  have DP := (((bright_pole_strict_mass_derivatives s m S0 W.1).1.comp x
    (actual_matter_hasDerivAt S B x X hv hDist)).const_mul M).congr_of_eventuallyEq EP
  have Q := actual_pair_measured_pulse_formula S B M x a b δ s M0 X A B₀ D G hv hDist W N
  have E := actual_settled_mass_pair_profile S B M x a b δ s M0 X.le A B₀ D G hv hDist W
  refine ⟨?_,Q.1.trans E.2.2.2.1.symm,Q.2.1,Q.2.2,?_⟩
  · unfold normalize
    rw [DC.deriv,zero_div,mul_zero]
  · unfold normalize
    rw [DP.deriv]
    change -16*Real.pi/(M*s*v)*(M*((-s*v/(16*Real.pi))*r)/r)=1
    field_simp [M0.ne',S0.ne',v0.ne',r0.ne',Real.pi_ne_zero]

/-- At the physical bare boundary the relevant measured response uses
only the right physical load germ. It supplies the same mass weight as
the settled theorem, rather than an independently fitted integrand. -/
theorem original_bare_pair_pulse_is_settled_mass_weight
    (S : SpectralPort ι) (B : BaseFirstTwo S) (M a b δ s : ℝ) (M0 : 0<M)
    (A : 0<a) (B₀ : 0<b) (D : 0<δ) (G : ∀ i,δ≤S.mass i^2)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S))
    (N : ∀ᶠ t in 𝓝[bareLoadDomain] 0, bareFirstWindow S B a b s t) :
    let m := lowest S 0
    let r := actualMatterSlope S B 0
    let p := fun t=>actualHeldPairDensity S M t a b s
    (-16*Real.pi/(M*s*matterVelocity s m)*(derivWithin p bareLoadDomain 0/r)) =
      settledMassPulse S B s m := by
  intro m r p
  have hzero : (0:ℝ)∈bareLoadDomain := by simp
  have W := (N.self_of_nhdsWithin hzero).2
  have m0 : 0<m := by unfold m; rw [lowest_eq S 0 le_rfl]; exact (loadedPort S 0 le_rfl).positive _
  have S0 : 0<s := by linarith [W.1]
  have v0 := matterVelocity_pos s m S0 W.1
  have r0 : 0<r := inv_pos.2 (actual_first_chart_data S B 0 le_rfl hv hDist).2.2.2.1
  have P := (original_pair_bare_right_scan_derivatives S B M a b δ s M0 A B₀ D G hv hDist N).1
  rw [P.derivWithin (uniqueDiffWithinAt_Ici (0:ℝ))]
  unfold settledMassPulse
  change -16*Real.pi/(M*s*matterVelocity s m)*
    ((-(M/(8*Real.pi))*windowTail (physicalTailAmplitude S B s) s m)/r) =
      2/(s*matterVelocity s m)*windowTail (physicalTailAmplitude S B s) s m/r
  field_simp [M0.ne',S0.ne',v0.ne',r0.ne',Real.pi_ne_zero]
  ring

#print axioms separated_packet_graph_odd_term_zero
#print axioms original_odd_measured_line_forcing
#print axioms calibrated_band_offset_and_gain
#print axioms original_same_body_interior_pulse_choices
#print axioms original_bare_pair_pulse_is_settled_mass_weight
end
end SAQG.Full.Dynamics.Section31
