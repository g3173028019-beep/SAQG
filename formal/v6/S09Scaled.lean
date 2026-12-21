import S09Drive

/-! The raw mixed matrix vanishes at zero amplitude. Cancel ε on the
punctured cut *after* deriving its first variation. No analytic extension
of a normalized table or C coefficient is an input. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 160000
set_option maxRecDepth 2200

open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Sections.Gravity.MaterialGramProjection
open Matrix
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev Col3 := Fin 3 → ℝ

theorem scalar_limit {f : ℝ → ℝ} {c : ℝ} (h : f 0=0 ∧ HasDerivAt f c 0) :
    Tendsto (fun e => e⁻¹ * f e) (𝓝[≠] (0:ℝ)) (𝓝 c) := by
  have E : (fun e => e⁻¹ * f e) = slope f 0 := by
    funext e
    simp [slope,h.1]
  rw [E]
  exact h.2.tendsto_slope

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev SqM (I : Type*) := Matrix I I ℝ
omit [Fintype I] [DecidableEq I] in
theorem scaled_matrix (M : ℝ → SqM I) (L : SqM I)
    (hm : ∀ i j, M 0 i j = 0 ∧ HasDerivAt (fun e => M e i j) (L i j) 0) :
    Tendsto (fun e : ℝ => e⁻¹ • M e) (𝓝[≠] (0:ℝ)) (𝓝 L) := by
  have h : Tendsto (fun e (i j : I) => e⁻¹ * M e i j) (𝓝[≠] (0:ℝ)) (𝓝 (fun i j => L i j)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact scalar_limit (f:=fun e => M e i j) (hm i j)
  exact h

theorem inv_limit {A : ℝ → SqM I} {L : SqM I} (h : Tendsto A (𝓝[≠] (0:ℝ)) (𝓝 L))
    (hd : L.det ≠ 0) :
    (∀ᶠ e in 𝓝[≠] (0:ℝ), (A e).det ≠ 0) ∧
    Tendsto (fun e => (A e)⁻¹) (𝓝[≠] (0:ℝ)) (𝓝 L⁻¹) := by
  have D : Continuous (fun B : SqM I => B.det) := continuous_id.matrix_det
  have hi : ContinuousAt Ring.inverse L.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_id.inv₀ hd
  exact ⟨h.eventually (D.continuousAt.eventually_ne hd),
    (continuousAt_matrix_inv L hi).tendsto.comp h⟩

theorem solve_at (M : SqM I) (r C : I → ℝ) (e : ℝ)
    (h : (e • M).det ≠ 0) (he : M *ᵥ C = r) :
    (e • M)⁻¹ *ᵥ (e • r) = C := by
  have R : (e • M) *ᵥ C = e • r := by rw [Matrix.smul_mulVec,he]
  rw [←R,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mulVec]

theorem scaled_limit (M : ℝ → SqM I) (r C : ℝ → I → ℝ) (L : SqM I) (a : I → ℝ)
    (hd : L.det ≠ 0)
    (hm : ∀ i j, M 0 i j = 0 ∧ HasDerivAt (fun e => M e i j) (L i j) 0)
    (hr : ∀ i, r 0 i = 0 ∧ HasDerivAt (fun e => r e i) (a i) 0)
    (eq : ∀ᶠ e in 𝓝[≠] (0:ℝ), M e *ᵥ C e = r e) :
    Tendsto C (𝓝[≠] (0:ℝ)) (𝓝 (L⁻¹ *ᵥ a)) := by
  let J := fun e : ℝ => e⁻¹ • M e
  let b := fun e : ℝ => e⁻¹ • r e
  let l := 𝓝[≠] (0:ℝ)
  obtain ⟨E,F⟩ := inv_limit (scaled_matrix M L hm) hd
  have B : Tendsto b l (𝓝 a) :=
    tendsto_pi_nhds.mpr (fun i => scalar_limit (f:=fun e => r e i) (hr i))
  have Q : Tendsto (fun e => (J e)⁻¹ *ᵥ b e) l (𝓝 (L⁻¹ *ᵥ a)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    change Tendsto (fun e => ∑ j, (J e)⁻¹ i j * b e j) l (𝓝 (∑ j, L⁻¹ i j * a j))
    apply tendsto_finsetSum
    intro j _
    have H : Continuous (fun A : SqM I => A i j) := continuous_id.matrix_elem i j
    have G : Tendsto (fun e => (J e)⁻¹ i j) l (𝓝 (L⁻¹ i j)) :=
      (H.tendsto L⁻¹).comp F
    exact G.mul (tendsto_pi_nhds.mp B j)
  apply Q.congr'
  filter_upwards [E,eq] with e hn he
  exact solve_at (M e) (r e) (C e) e⁻¹ hn he

#print axioms scaled_limit
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
