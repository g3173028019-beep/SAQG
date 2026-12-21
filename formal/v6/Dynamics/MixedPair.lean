import Dynamics.LoadedPair
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Probability.Kernel.Defs

/-! Measurability of the same loaded spectral law, using matrix functional
calculus rather than measurable eigenvectors. Repeated levels are retained
and automatically tested with their combined spectral projections. -/

noncomputable section
open Matrix MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology
namespace SAQG.Full.Dynamics

set_option maxHeartbeats 250000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev LoadRange (B : ℝ) := Set.Icc (0:ℝ) B

def loadedLevelLaw (S : SpectralPort ι) (B : ℝ) (c : LoadRange B) : Measure ℝ :=
  let P := loadedPort S c.val c.property.1
  ∑ i, ENNReal.ofReal (P.p i) • Measure.dirac (P.mass i)

theorem loadedLevelLaw_probability (S : SpectralPort ι) (B : ℝ) (c : LoadRange B) :
    IsProbabilityMeasure (loadedLevelLaw S B c) := by
  let P := loadedPort S c.val c.property.1
  refine ⟨?_⟩
  change (∑ i, ENNReal.ofReal (P.p i) • Measure.dirac (P.mass i)) univ = 1
  rw [← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [smul_apply,smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => P.p_nonneg i),P.p_unit]
  norm_num

theorem loadedLevelLaw_Iio (S : SpectralPort ι) (B : ℝ) (c : LoadRange B) (t : ℝ) :
    loadedLevelLaw S B c (Iio t) = ENNReal.ofReal
      (∑ i, if (loadedPort S c.val c.property.1).mass i < t then
        (loadedPort S c.val c.property.1).p i else 0) := by
  let P := loadedPort S c.val c.property.1
  change (∑ i, ENNReal.ofReal (P.p i) • Measure.dirac (P.mass i)) (Iio t) = _
  rw [← Measure.sum_fintype,Measure.sum_apply _ measurableSet_Iio,tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => by
      split
      · exact P.p_nonneg i
      · exact le_rfl)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : P.mass i < t
  · rw [ite_eq_left hi,smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem hi,mul_one]
  · rw [ite_eq_right hi,smul_apply,smul_eq_mul,Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem hi,mul_zero,ENNReal.ofReal_zero]

theorem loadedMatrixContinuous (S : SpectralPort ι) (B : ℝ) :
    Continuous (fun c : LoadRange B => loadedSquaredMass S (c : ℝ)) := by
  unfold loadedSquaredMass
  exact continuous_const.add (continuous_subtypeVal.smul continuous_const)

/-- In the real operator norm the Hermitian spectral calculus is an
isometry; no complex eigenbasis is introduced. -/
local instance realMatrixIsometricCFC : IsometricContinuousFunctionalCalculus ℝ
    (Matrix ι ι ℝ) IsSelfAdjoint where
  isometric A ha := by
    let h := ha.isHermitian
    have hn (f : C(spectrum ℝ A, ℝ)) : ‖h.cfcAux f‖ = ‖f‖ := by
      rw [Matrix.IsHermitian.cfcAux_apply, Unitary.conjStarAlgAut_apply]
      let U := h.eigenvectorUnitary
      let g := fun i : ι => f ⟨h.eigenvalues i, h.eigenvalues_mem_spectrum_real i⟩
      change ‖(U : Matrix ι ι ℝ)*diagonal g*((star U : unitary (Matrix ι ι ℝ)) :
        Matrix ι ι ℝ)‖ = ‖f‖
      rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal]
      apply le_antisymm
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2
          (fun i => ContinuousMap.norm_coe_le_norm f ⟨h.eigenvalues i,h.eigenvalues_mem_spectrum_real i⟩)
      · apply (ContinuousMap.norm_le f (norm_nonneg g)).2
        intro x
        have hx : (x : ℝ) ∈ Set.range h.eigenvalues := by
          rw [← h.spectrum_real_eq_range_eigenvalues]
          exact x.property
        obtain ⟨i,hi⟩ := hx
        have H : (⟨h.eigenvalues i,h.eigenvalues_mem_spectrum_real i⟩ : spectrum ℝ A) = x :=
          Subtype.ext hi
        have hh := norm_le_pi_norm g i
        change ‖f ⟨h.eigenvalues i,h.eigenvalues_mem_spectrum_real i⟩‖ ≤ ‖g‖ at hh
        simpa only [H] using hh
    have he : (cfcHom ha : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] Matrix ι ι ℝ) = h.cfcAux :=
      h.cfcHom_eq_cfcAux
    rw [he]
    refine Isometry.of_dist_eq fun f g => ?_
    rw [dist_eq_norm,dist_eq_norm,← map_sub,hn]

theorem loadedSpectralTest_Continuous (S : SpectralPort ι) (B : ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) :
    Continuous (fun c : LoadRange B => ∑ i,
      (loadedPort S c.val c.property.1).p i * f ((loadedPort S c.val c.property.1).mass i)) := by
  let D0 : Matrix ι ι ℝ := diagonal (fun i => S.mass i^2)
  let v := spectralColumn S
  let V := vecMulVec v v
  let K := ‖D0‖ + |B| * ‖V‖
  have hBound (c : LoadRange B) : ‖loadedSquaredMass S c.val‖ ≤ K := by
    change ‖D0+c.val • V‖ ≤ ‖D0‖+|B| * ‖V‖
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg c.property.1]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right (c.property.2.trans (le_abs_self B)) (norm_nonneg V)) _
  have hSpec (c : LoadRange B) : spectrum ℝ (loadedSquaredMass S c.val) ⊆ Icc (-K) K := by
    intro t ht
    apply abs_le.1
    have H := spectrum.norm_le_norm_of_mem ht
    rw [Real.norm_eq_abs] at H
    exact H.trans (hBound c)
  have hCFC := (continuousOn_cfc (A := Matrix ι ι ℝ) (p := IsSelfAdjoint)
    (s:=Icc (-K) K) isCompact_Icc f hf.continuousOn).comp_continuous
      (loadedMatrixContinuous S B)
      (fun c => ⟨(loaded_posDef S c.val c.property.1).isHermitian.isSelfAdjoint,hSpec c⟩)
  have hCont : Continuous (fun c : LoadRange B => v ⬝ᵥ (cfc f (loadedSquaredMass S c.val))*ᵥ v) := by
    exact continuous_const.dotProduct (hCFC.matrix_mulVec continuous_const)
  convert hCont using 1
  funext c
  let P := loadedPort S c.val c.property.1
  let h := (loaded_posDef S c.val c.property.1).isHermitian
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hC : cfc f (loadedSquaredMass S c.val) =
      U * diagonal (fun i => f (P.mass i)) * Uᵀ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rw [RCLike.ofReal_real_eq_id]
    change U * diagonal (fun i => f (P.mass i)) * star U = _
    rw [transpose_star_real]
  rw [hC, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm]
  change (∑ i, P.p i*f (P.mass i)) =
    (Uᵀ *ᵥ v) ⬝ᵥ (diagonal (fun i => f (P.mass i))) *ᵥ (Uᵀ *ᵥ v)
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal]
  change ((Uᵀ *ᵥ v) i)^2 * f (P.mass i) =
    (Uᵀ *ᵥ v) i * (f (P.mass i) * (Uᵀ *ᵥ v) i)
  ring

def cutoffRamp (t : ℝ) (n : ℕ) (x : ℝ) : ℝ := min 1 (max 0 ((n:ℝ)*(t-x)))

theorem tendsto_cutoffRamp (t x : ℝ) :
    Tendsto (fun n : ℕ => cutoffRamp t n x) atTop (𝓝 (if x<t then 1 else 0)) := by
  by_cases h : x<t
  · rw [ite_eq_left h]
    apply tendsto_const_nhds.congr'
    have hpos : 0 < t-x := sub_pos.2 h
    obtain ⟨N, hN⟩ := exists_nat_ge ((t-x)⁻¹)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h₀ : (t-x)⁻¹ ≤ (n:ℝ) := hN.trans (by exact_mod_cast hn)
    have h₁ := (div_le_iff₀ hpos).1 (by simpa [one_div] using h₀ : 1/(t-x) ≤ (n:ℝ))
    simp [cutoffRamp,min_eq_left (h₁.trans (le_max_right _ _))]
  · rw [ite_eq_right h]
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    simp [cutoffRamp,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
      (sub_nonpos.2 (le_of_not_gt h)))]

theorem loadedLevelLaw_Iio_measurable (S : SpectralPort ι) (B t : ℝ) :
    Measurable (fun c : LoadRange B => loadedLevelLaw S B c (Iio t)) := by
  let G : LoadRange B → ℝ := fun c => ∑ i,
    if (loadedPort S c.val c.property.1).mass i < t then (loadedPort S c.val c.property.1).p i else 0
  have hEq : (fun c => loadedLevelLaw S B c (Iio t)) = fun c => ENNReal.ofReal (G c) :=
    funext (fun c => loadedLevelLaw_Iio S B c t)
  rw [hEq]
  apply Measurable.ennreal_ofReal
  let F : ℕ → LoadRange B → ℝ := fun n c => ∑ i, (loadedPort S c.val c.property.1).p i *
    cutoffRamp t n ((loadedPort S c.val c.property.1).mass i)
  have hRamp (n : ℕ) : Continuous (cutoffRamp t n) := by unfold cutoffRamp; fun_prop
  have hF (n : ℕ) : Measurable (F n) := (loadedSpectralTest_Continuous S B _ (hRamp n)).measurable
  have hLim : Tendsto F atTop (𝓝 G) := by
    rw [tendsto_pi_nhds]
    intro c
    let P := loadedPort S c.val c.property.1
    change Tendsto (fun n => ∑ i, P.p i*cutoffRamp t n (P.mass i)) atTop
      (𝓝 (∑ i, if P.mass i<t then P.p i else 0))
    apply tendsto_finsetSum
    intro i _
    have H := (tendsto_cutoffRamp t (P.mass i)).const_mul (P.p i)
    simpa only [mul_ite,mul_one,mul_zero] using H
  exact measurable_of_tendsto_metrizable hF hLim

theorem loadedLevelLaw_measurable (S : SpectralPort ι) (B : ℝ) :
    Measurable (loadedLevelLaw S B) := by
  let hProb : ∀ c, IsProbabilityMeasure (loadedLevelLaw S B c) := loadedLevelLaw_probability S B
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (μ := loadedLevelLaw S B) (borel_eq_generateFrom_Iio ℝ) isPiSystem_Iio ?_
  rintro _ ⟨t,rfl⟩
  exact loadedLevelLaw_Iio_measurable S B t


def loadedLevelKernel (S : SpectralPort ι) (B : ℝ) : Kernel (LoadRange B) ℝ :=
  ⟨loadedLevelLaw S B, loadedLevelLaw_measurable S B⟩

instance loadedLevelKernel_markov (S : SpectralPort ι) (B : ℝ) :
    IsMarkovKernel (loadedLevelKernel S B) :=
  ⟨loadedLevelLaw_probability S B⟩

#print axioms loadedLevelLaw_measurable
end SAQG.Full.Dynamics
