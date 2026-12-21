import Quantum.Section14ExpDifferential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The ambient matrix exponential really has a smooth local inverse
at the identity. Nearby transpose-symmetric inputs have symmetric
local logarithms; nearby symmetric-unitary inputs have symmetric
skew-Hermitian local logarithms. These are coordinate preparations for
re-centering the actual §14 orbits, not assumptions of their isometry. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm Topology ContDiff
open Matrix NormedSpace Set Filter
namespace SAQG.Quantum

variable (K : Type) [RCLike K]

theorem section14MatrixExp_smoothAt_origin :
    ContDiffAt K 3 (fun A : Section14Mat K => exp A) 0 :=
  (NormedSpace.exp_analytic (𝕂 := K) (0:Section14Mat K)).contDiffAt

theorem section14MatrixExp_fderiv_at_origin :
    HasFDerivAt (fun A : Section14Mat K => exp A)
      ((ContinuousLinearEquiv.refl K (Section14Mat K) : Section14Mat K ≃L[K] Section14Mat K) :
        Section14Mat K →L[K] Section14Mat K) 0 := by
  refine (section14ExpFD_valid (0:Section14Mat K)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro X
  change section14ExpFD 0 X=X
  simpa only [NormedSpace.exp_zero,one_mul] using
    section14ExpFD_commuting (0:Section14Mat K) X (Commute.zero_left X)

noncomputable def section14MatrixExp_originChart : OpenPartialHomeomorph
    (Section14Mat K) (Section14Mat K) :=
  (section14MatrixExp_smoothAt_origin K).toOpenPartialHomeomorph (fun A => exp A)
    (section14MatrixExp_fderiv_at_origin K) (by decide)

noncomputable def section14MatrixLogNearIdentity : Section14Mat K → Section14Mat K :=
  (section14MatrixExp_originChart K).symm

theorem section14MatrixLogNearIdentity_zero :
    section14MatrixLogNearIdentity K 1=0 := by
  have h := (section14MatrixExp_smoothAt_origin K).localInverse_apply_image
    (section14MatrixExp_fderiv_at_origin K) (by decide : (3:ℕ∞ω) ≠ 0)
  simpa only [section14MatrixLogNearIdentity,section14MatrixExp_originChart,
    ContDiffAt.toOpenPartialHomeomorph,ContDiffAt.localInverse,HasStrictFDerivAt.localInverse,NormedSpace.exp_zero] using h

theorem section14MatrixLogNearIdentity_smooth :
    ContDiffAt K 3 (section14MatrixLogNearIdentity K) 1 := by
  have h := (section14MatrixExp_smoothAt_origin K).to_localInverse
    (section14MatrixExp_fderiv_at_origin K) (by decide : (3:ℕ∞ω) ≠ 0)
  simpa only [section14MatrixLogNearIdentity,section14MatrixExp_originChart,
    ContDiffAt.toOpenPartialHomeomorph,ContDiffAt.localInverse,HasStrictFDerivAt.localInverse,NormedSpace.exp_zero] using h

private theorem section14Exp_originChart_mem :
    (0:Section14Mat K) ∈ (section14MatrixExp_originChart K).source :=
  (section14MatrixExp_smoothAt_origin K).mem_toOpenPartialHomeomorph_source
    (section14MatrixExp_fderiv_at_origin K) (by decide)

private theorem section14Exp_originChart_target_mem :
    (1:Section14Mat K) ∈ (section14MatrixExp_originChart K).target := by
  have h := (section14MatrixExp_smoothAt_origin K).image_mem_toOpenPartialHomeomorph_target
    (section14MatrixExp_fderiv_at_origin K) (by decide : (3:ℕ∞ω) ≠ 0)
  simpa only [section14MatrixExp_originChart, NormedSpace.exp_zero] using h

theorem section14MatrixLogNearIdentity_exp :
    ∀ᶠ A in 𝓝 (1:Section14Mat K), exp (section14MatrixLogNearIdentity K A)=A := by
  let U := section14MatrixExp_originChart K
  filter_upwards [U.open_target.mem_nhds (section14Exp_originChart_target_mem K)] with A hA
  exact U.right_inv hA

private theorem section14MatrixLogNearIdentity_injSet :
    ∃ S ∈ 𝓝 (0:Section14Mat K), Set.InjOn (fun A : Section14Mat K => exp A) S := by
  let U := section14MatrixExp_originChart K
  exact ⟨U.source,U.open_source.mem_nhds (section14Exp_originChart_mem K),U.injOn⟩

theorem section14MatrixLogNearIdentity_transpose :
    ∀ᶠ A in 𝓝 (1:Section14Mat K), Aᵀ=A →
      (section14MatrixLogNearIdentity K A)ᵀ=section14MatrixLogNearIdentity K A := by
  obtain ⟨S,hS,hInj⟩ := section14MatrixLogNearIdentity_injSet K
  have hL := (section14MatrixLogNearIdentity_smooth K).continuousAt
  have he : Tendsto (section14MatrixLogNearIdentity K) (𝓝 1) (𝓝 (0:Section14Mat K)) := by
    simpa only [section14MatrixLogNearIdentity_zero] using hL.tendsto
  have hT : Tendsto (fun A : Section14Mat K => (section14MatrixLogNearIdentity K A)ᵀ)
      (𝓝 1) (𝓝 0) := by
    have hb : Continuous (fun A : Section14Mat K => Aᵀ) := continuous_id.matrix_transpose
    have hz : (0:Section14Mat K)ᵀ=0 := by ext i j; rfl
    have hh := (hb.tendsto (0:Section14Mat K)).comp he
    simpa only [Function.comp_def,hz] using hh
  filter_upwards [he.eventually hS,hT.eventually hS,section14MatrixLogNearIdentity_exp K]
    with A hSA hSTA hExp hSym
  apply hInj hSTA hSA
  calc
    exp ((section14MatrixLogNearIdentity K A)ᵀ) =
        (exp (section14MatrixLogNearIdentity K A))ᵀ := Matrix.exp_transpose _
    _ = exp (section14MatrixLogNearIdentity K A) := by rw [hExp,hSym]

theorem section14MatrixLogNearIdentity_unitary :
    ∀ᶠ A in 𝓝 (1:Section14Mat ℂ), Aᴴ=A⁻¹ →
      (section14MatrixLogNearIdentity ℂ A)ᴴ= -section14MatrixLogNearIdentity ℂ A := by
  obtain ⟨S,hS,hInj⟩ := section14MatrixLogNearIdentity_injSet ℂ
  have hL := (section14MatrixLogNearIdentity_smooth ℂ).continuousAt
  have he : Tendsto (section14MatrixLogNearIdentity ℂ) (𝓝 1) (𝓝 (0:Section14Mat ℂ)) := by
    simpa only [section14MatrixLogNearIdentity_zero] using hL.tendsto
  have hT : Tendsto (fun A : Section14Mat ℂ => (section14MatrixLogNearIdentity ℂ A)ᴴ)
      (𝓝 1) (𝓝 0) := by
    have hb : Continuous (fun A : Section14Mat ℂ => Aᴴ) := continuous_id.matrix_conjTranspose
    have hz : (0:Section14Mat ℂ)ᴴ=0 := by ext i j; simp [Matrix.conjTranspose_apply]
    have hh := (hb.tendsto (0:Section14Mat ℂ)).comp he
    simpa only [Function.comp_def,hz] using hh
  have hN : Tendsto (fun A : Section14Mat ℂ => -section14MatrixLogNearIdentity ℂ A)
      (𝓝 1) (𝓝 0) := by simpa using he.neg
  filter_upwards [hT.eventually hS,hN.eventually hS,section14MatrixLogNearIdentity_exp ℂ]
    with A hSTA hSNA hExp hU
  apply hInj hSTA hSNA
  calc
    exp ((section14MatrixLogNearIdentity ℂ A)ᴴ) =
        (exp (section14MatrixLogNearIdentity ℂ A))ᴴ := Matrix.exp_conjTranspose _
    _ = Aᴴ := congrArg Matrix.conjTranspose hExp
    _ = A⁻¹ := hU
    _ = (exp (section14MatrixLogNearIdentity ℂ A))⁻¹ :=
      congrArg (fun V : Section14Mat ℂ => V⁻¹) hExp.symm
    _ = exp (-section14MatrixLogNearIdentity ℂ A) :=
      (Matrix.exp_neg (section14MatrixLogNearIdentity ℂ A)).symm

#print axioms section14MatrixExp_fderiv_at_origin
#print axioms section14MatrixLogNearIdentity_smooth
#print axioms section14MatrixLogNearIdentity_exp
#print axioms section14MatrixLogNearIdentity_transpose
#print axioms section14MatrixLogNearIdentity_unitary
end SAQG.Quantum
