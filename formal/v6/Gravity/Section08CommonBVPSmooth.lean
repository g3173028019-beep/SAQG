import Gravity.GeodesicRescaled

/-! The actual normalized BVP is jointly C^n at every order supplied by the
chart inputs; n=5 is the mixed scale²/time³ case in §8.3. -/
namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set Filter GeodesicBVP GeodesicParamJet
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
variable {P E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

theorem UniformChart.fixed_Cn (U : UniformChart P E) (n : ℕ) (hn : n≠0)
    (hs : ContDiff ℝ n U.scale) (ho : ContDiff ℝ n U.origin)
    (he : ContDiff ℝ n U.direction) (hΓ : ContDiff ℝ n U.Γ) :
    ContDiff ℝ n (fun p => ((U.tube p).fixed : PathFn E)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let k := 2*((U.b^2*U.L)*(U.A+U.R)^2+2*(U.b*U.K)*(U.A+U.R))
  have hk : 0≤k := by
    unfold k
    positivity [U.A_nonneg,U.R_nonneg,U.b_nonneg,U.K_nonneg,U.L_nonneg]
  exact tube_fixed_contDiffAt U.tube p n (by exact_mod_cast hn) U.R k hk U.contract
    (U.fixed_inside p) (.of_forall fun _=>rfl) (.of_forall fun _=>le_rfl)
    (smooth_tube_update_contDiffAt U.tube U.scaledΓ n _ contDiffAt_const he.contDiffAt
      (U.scaledΓ_contDiff n hs ho hΓ) (fun _ _=>rfl))

theorem UniformChart.normalizedEnergy_Cn (U : UniformChart P E) (n : ℕ) (hn : n≠0)
    (hs : ContDiff ℝ n U.scale) (ho : ContDiff ℝ n U.origin)
    (he : ContDiff ℝ n U.direction) (hΓ : ContDiff ℝ n U.Γ) (hg : ContDiff ℝ n U.g) :
    ContDiff ℝ n U.normalizedEnergy := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact chartSignedEnergy_contDiffAt U.tube U.scaledMetric n p
    (U.scaledMetric_contDiff n hs ho hg)
    contDiffAt_const he.contDiffAt (U.fixed_Cn n hn hs ho he hΓ).contDiffAt

#print axioms UniformChart.fixed_Cn
#print axioms UniformChart.normalizedEnergy_Cn
end
end SAQG.Sections.Gravity.GeodesicRescaled
