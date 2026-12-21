import Gravity.MaterialCKActualTimeGradientRescale
import Gravity.MaterialCKOrderedHarmonicSolve
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Pass the *computed physical C* to its fixed-gradient amplitude
limit using the actual differentiated projected B_tt, not an assumed
analytic family of output coefficients. At ε=0 the true raw mixed
matrix is singular; only its proved ε-normalized table is inverted. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialGramProjection
open Matrix Filter Set
open scoped Topology Matrix Matrix.Norms.Operator BigOperators
noncomputable section
set_option maxHeartbeats 1350000

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_actual_computed_C_fixed_gradient_amplitude_limit
    (κ : ℝ) (F : ℝ→H→Laboratory) (U Ui : ℝ→H→M3) (q : H)
    (d : Fin 4→H) (N : ℝ→Fin 9→Tangent)
    (α β : ℝ) (hα : α≠0) (hβ : β≠0)
    (T : ℝ→Matrix (Fin 3) (Fin 3) ℝ) (hT : AnalyticRows T 0) (hT0 : (T 0).det≠0)
    (b : Fin 3→ℝ)
    (hr0 : actualSourceProjectedTimeRhs κ (F 0) (U 0) (Ui 0) q d (N 0)=0)
    (hrD : ∀ i : Fin 3,
      HasDerivAt (fun ε=>actualSourceProjectedTimeRhs κ (F ε) (U ε) (Ui ε) q d (N ε) i) (b i) 0)
    (Hrows : ∀ᶠ ε in 𝓝[≠] (0:ℝ),
      AnalyticFieldAt (F ε) (U ε) (Ui ε) q ∧
      (actualMaterialNineNormalMatrix κ (F ε) (U ε) (Ui ε) q d (N ε)).det≠0 ∧
      (∀ a i j : Fin 3, targetPair κ (N ε (Fin.natAdd 6 a))
        (secondForm (F ε) (U ε) (Ui ε) (d i.succ) (d j.succ) q)=0) ∧
      actualSourceProjectedMixedRows κ (F ε) (U ε) (Ui ε) q d (N ε) =
        ε • (T ε * actualSourceGradientMatrix α β)) :
    Tendsto (fun ε=>actualSourceMixedTimeCoefficients
      (actualMaterialMissingArray κ (F ε) (U ε) (Ui ε) q d (N ε)))
        (𝓝[≠] (0:ℝ))
        (𝓝 (actualSourceGradientMatrix α⁻¹ β⁻¹ *ᵥ ((T 0)⁻¹ *ᵥ b))) := by
  let R := fun ε=>actualSourceProjectedTimeRhs κ (F ε) (U ε) (Ui ε) q d (N ε)
  let W := fun ε : ℝ=>ε⁻¹ • R ε
  let l := 𝓝[≠] (0:ℝ)
  have H_W (i : Fin 3) : Tendsto (fun ε=>W ε i) l (𝓝 (b i)) := by
    have E : R 0 i=0 := congrArg (fun v : Fin 3→ℝ=>v i) hr0
    have D : HasDerivAt (fun ε=>R ε i) (b i) 0 := hrD i
    have S := D.tendsto_slope
    have V : (fun ε=>W ε i)=slope (fun ε=>R ε i) 0 := by
      funext ε
      simp [W,slope,E]
    exact V ▸ S
  have H_I (i j : Fin 3) : Tendsto (fun ε=>(T ε)⁻¹ i j) l (𝓝 ((T 0)⁻¹ i j)) :=
    ((hT.nonsing_inv hT0 i j).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have H_S (i : Fin 3) : Tendsto (fun ε=>((T ε)⁻¹ *ᵥ W ε) i) l (𝓝 (((T 0)⁻¹ *ᵥ b) i)) := by
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    exact (((H_I i 0).mul (H_W 0)).add ((H_I i 1).mul (H_W 1))).add ((H_I i 2).mul (H_W 2))
  let G := actualSourceGradientMatrix α⁻¹ β⁻¹
  have H_G (i : Fin 3) : Tendsto (fun ε=>(G *ᵥ ((T ε)⁻¹ *ᵥ W ε)) i) l
      (𝓝 ((G *ᵥ ((T 0)⁻¹ *ᵥ b)) i)) := by
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three] at H_S ⊢
    exact ((tendsto_const_nhds.mul (H_S 0)).add
      (tendsto_const_nhds.mul (H_S 1))).add (tendsto_const_nhds.mul (H_S 2))
  have Nd : ∀ᶠ ε in l, (T ε).det≠0 :=
    (hT.det.continuousAt.eventually_ne hT0).filter_mono nhdsWithin_le_nhds
  have NZ : ∀ᶠ ε in l, ε≠0 := self_mem_nhdsWithin
  have EE : (fun ε=>G *ᵥ ((T ε)⁻¹ *ᵥ W ε)) =ᶠ[l] fun ε =>
      actualSourceMixedTimeCoefficients (actualMaterialMissingArray κ (F ε) (U ε) (Ui ε) q d (N ε)) := by
    filter_upwards [Hrows,Nd,NZ] with ε hrows hInv hnz
    symm
    refine original_actual_C_ordered_rescaling_at_finite_nonzero_amplitude κ hrows.1 d (N ε)
      hrows.2.1 hrows.2.2.1 ε α β hnz hα hβ (T ε) (W ε) hInv hrows.2.2.2 ?_
    change R ε = ε • (ε⁻¹ • R ε)
    rw [smul_smul,mul_inv_cancel₀ hnz,one_smul]
  have Z : Tendsto (fun ε=>G *ᵥ ((T ε)⁻¹ *ᵥ W ε)) l (𝓝 (G *ᵥ ((T 0)⁻¹ *ᵥ b))) :=
    tendsto_pi_nhds.mpr H_G
  exact Z.congr' EE

#print axioms original_actual_computed_C_fixed_gradient_amplitude_limit
end
end SAQG.Sections.Gravity.MaterialGramConnection
