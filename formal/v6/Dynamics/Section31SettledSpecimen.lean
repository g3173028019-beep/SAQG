import Dynamics.Section31PulseReadout

/-! A genuine equal-dressed-weight two-level body realizes both the
source's resolved bare pulse and a nonzero exact settled offset interval
on the very same fixed invariant band. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open Set Filter Section16PoleOnset
open scoped Topology
noncomputable section
set_option maxHeartbeats 1100000

theorem original_two_level_pulse_and_finite_settled_realizable
    (M m Δ : ℝ) (M0 : 0<M) (m0 : 0<m) (D : 0<Δ) (DM : Δ<2*m) :
    ∃ (S : SpectralPort (Fin 2)) (xhi : ℝ)
      (L : baseGap S 0=m) (U : baseGap S 1=m+Δ),
    let B := twoBaseFirst S m Δ D L U
    let s := 4*m+Δ
    let P := settledMassPulse S B s (lowest S 0)
    let R := fun t=>actualHeldPairDensity S M t Δ Δ s
    let denom := M*(phi s (lowest S 0)-phi s (lowest S xhi))
    let C := (R 0-R xhi)/denom
    0<xhi ∧ (∀ i,S.w i=1/2) ∧
      (∀ x (H : x∈Icc 0 xhi), s∈Ioo (4*lowest S x) (firstWindowUpper S B x Δ Δ H.1)) ∧
      (3/5<P ∧ P<2/3) ∧ (0<denom ∧ 0<C ∧ C<1) := by
  obtain ⟨S,L,U,W⟩ := actual_two_level_equal_dressed_weights m Δ m0 D
  let B := twoBaseFirst S m Δ D L U
  let s := 4*m+Δ
  have hv (i : Fin 2) : 0<S.w i := by rw [W]; norm_num
  have hDist := physical_two_distinct_visible_base S m Δ D L U
  have Gap (i : Fin 2) : m≤S.mass i^2 := by
    change m≤baseGap S i
    fin_cases i
    · change m≤baseGap S (0:Fin 2)
      rw [L]
    · change m≤baseGap S (1:Fin 2)
      rw [U]
      linarith
  have N₀ := actual_two_level_entire_probe_window S m Δ m0 D DM L U W
  have N := bare_two_level_window_persists S m Δ Δ Δ s D L U hv hDist D D N₀
  obtain ⟨ε,ε0,E⟩ := Metric.mem_nhdsWithin_iff.1 N
  let xhi := ε/2
  have X : 0<xhi := by unfold xhi; positivity
  have Common (x : ℝ) (H : x∈Icc 0 xhi) :
      s∈Ioo (4*lowest S x) (firstWindowUpper S B x Δ Δ H.1) := by
    have T : x∈Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg H.1]
      have J := H.2
      unfold xhi at J
      linarith
    exact (E (show x∈Metric.ball (0:ℝ) ε ∩ bareLoadDomain from ⟨T,H.1⟩)).2
  have F := original_bare_pair_pulse_is_settled_mass_weight S B M Δ Δ m s
      M0 D D m0 Gap hv hDist N
  have P := (original_two_level_bare_actual_pulse_and_012 S M m Δ m M0 m0 D DM L U W m0 Gap).2.1
  have PE : 3/5<settledMassPulse S B s (lowest S 0) ∧
      settledMassPulse S B s (lowest S 0)<2/3 := by
    rw [←F]
    exact P
  have C := actual_settled_same_body_mass_comparison S B M 0 xhi Δ Δ m s
    M0 le_rfl X D D m0 Gap hv hDist Common
  exact ⟨S,xhi,L,U,X,W,Common,PE,C.2.1,C.2.2.2.2.1,C.2.2.2.2.2.1⟩

#print axioms original_two_level_pulse_and_finite_settled_realizable
end
end SAQG.Full.Dynamics.Section31
