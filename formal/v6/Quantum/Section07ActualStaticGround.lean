import Quantum.Section07ForceEigenbranch
import Quantum.Section07TransitionSpectrum
import Quantum.Section07ElasticVisibility

/-! Original resolved §7.5 static response. The normalized local
eigenstate is proved to stay the actual ground under a small real
force. The cutoff concerns its actual bright transitions only. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Topology
open Filter InnerProductSpace
namespace SAQG.Quantum.Section07

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def actualAffineForce (A G : E→L[ℂ]E) (j : ℝ) : E→ₗ[ℂ]E :=
  A.toLinearMap-(j:ℂ) • G.toLinearMap

private theorem rejectedGround_orthogonal (Ω w : E) (hΩ : ‖Ω‖=1) :
    ⟪Ω,rejectedGroundProjection Ω w⟫_ℂ=0 := by
  rw [rejected_ground_projection_apply,inner_sub_right,inner_smul_right,
    ground_expectation_one Ω hΩ,mul_one,sub_self]

private theorem measured_ground_exact_rejection
    (A : E→ₗ[ℂ]E) (hA : A.IsSymmetric) (Ω w : E) (h0 : A Ω=0) :
    measuredExpectation A w=measuredExpectation A (rejectedGroundProjection Ω w) := by
  have hOr : ⟪Ω,A w⟫_ℂ=0 := by
    rw [←hA, h0,inner_zero_left]
  unfold measuredExpectation
  rw [rejected_ground_projection_apply,map_sub,map_smul,h0,smul_zero,sub_zero,
    inner_sub_left,inner_smul_left,hOr,mul_zero,sub_zero]

private theorem measured_force_bound (G : E→L[ℂ]E) (q : E) :
    |measuredExpectation G.toLinearMap q|≤‖G‖*‖q‖^2 := by
  calc
    _ ≤ ‖⟪q,G q⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖q‖*‖G q‖ := norm_inner_le_norm _ _
    _ ≤ ‖q‖*(‖G‖*‖q‖) := mul_le_mul_of_nonneg_left (G.le_opNorm q) (norm_nonneg _)
    _ = _ := by ring

private theorem measured_actual_force (A G : E→L[ℂ]E) (j : ℝ) (q : E) :
    measuredExpectation (actualAffineForce A G j) q=
      measuredExpectation A.toLinearMap q-j*measuredExpectation G.toLinearMap q := by
  unfold actualAffineForce measuredExpectation
  rw [LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_right,inner_smul_right,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private theorem actual_force_ground_near
    [CompleteSpace E] (A G : E→L[ℂ]E) (hA : A.toLinearMap.IsSymmetric)
    (hG : G.toLinearMap.IsSymmetric) (Ω ψ : E) (Δ j e : ℝ) (hΔ : 0<Δ)
    (hΩ : ‖Ω‖=1) (hψ : ‖ψ‖=1) (h0 : A Ω=0)
    (hGap : ∀ q : E, ⟪Ω,q⟫_ℂ=0 → Δ*‖q‖^2≤measuredExpectation A.toLinearMap q)
    (hEigen : A ψ-j • G ψ=e • ψ)
    (hNear : ‖Ω-ψ‖<1/2) (hSmall : |j| *‖G‖<Δ/4) (hEnergy : |e|<Δ/4) :
    ∀ w : E, ‖w‖=1 → e≤measuredExpectation (actualAffineForce A G j) w := by
  let B := actualAffineForce A G j
  let T := centeredObservable B e
  have hB : B.IsSymmetric := hA.sub (hG.smul (Complex.conj_ofReal _))
  have hT : T.IsSymmetric := centeredObservable_symmetric B hB e
  have hT0 : T ψ=0 := by
    change (A ψ-j • G ψ)-e • ψ=0
    rw [hEigen,sub_self]
  have hTpos (q : E) (hq : ⟪ψ,q⟫_ℂ=0) : 0≤measuredExpectation T q := by
    have hv : ‖⟪Ω,q⟫_ℂ‖ ≤ (1/2)*‖q‖ := by
      have hEq : ⟪Ω-ψ,q⟫_ℂ=⟪Ω,q⟫_ℂ := by rw [inner_sub_left,hq,sub_zero]
      rw [←hEq]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hNear.le (norm_nonneg _))
    have hVs : ‖⟪Ω,q⟫_ℂ‖^2≤(1/4)*‖q‖^2 := by
      have hh := pow_le_pow_left₀ (norm_nonneg _) hv 2
      nlinarith only [hh]
    have hApos := hGap (rejectedGroundProjection Ω q) (rejectedGround_orthogonal Ω q hΩ)
    rw [←actual_elastic_rejection_identity Ω q hΩ,
      ←measured_ground_exact_rejection A.toLinearMap hA Ω q h0] at hApos
    have hAS : 3/4*Δ*‖q‖^2≤measuredExpectation A.toLinearMap q := by
      have hh := mul_le_mul_of_nonneg_left hVs hΔ.le
      linarith only [hApos,hh]
    have hGS : j*measuredExpectation G.toLinearMap q≤Δ/4*‖q‖^2 :=
      calc
        _ ≤ |j*measuredExpectation G.toLinearMap q| := le_abs_self _
        _ ≤ |j| *(‖G‖*‖q‖^2) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (measured_force_bound G q) (abs_nonneg j)
        _ = (|j| *‖G‖)*‖q‖^2 := by rw [mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right hSmall.le (sq_nonneg _)
    have hEV : e*‖q‖^2≤(Δ/4)*‖q‖^2 :=
      mul_le_mul_of_nonneg_right ((le_abs_self e).trans hEnergy.le) (sq_nonneg _)
    have hE : measuredExpectation T q=measuredExpectation B q-e*‖q‖^2 := by
      unfold T centeredObservable measuredExpectation
      rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,inner_sub_right,
        inner_smul_right,inner_self_eq_norm_sq_to_K (𝕜:=ℂ),Complex.sub_re]
      change _ - ((e:ℂ)*((‖q‖:ℝ):ℂ)^2).re = _
      simp [pow_two,Complex.mul_re,Complex.mul_im]
    rw [hE]
    have hb : measuredExpectation B q=measuredExpectation A.toLinearMap q-
        j*measuredExpectation G.toLinearMap q := measured_actual_force A G j q
    rw [hb]
    nlinarith only [hAS,hGS,hEV,mul_nonneg hΔ.le (sq_nonneg ‖q‖)]
  intro w hw
  have hz := hTpos (rejectedGroundProjection ψ w) (rejectedGround_orthogonal ψ w hψ)
  rw [←measured_ground_exact_rejection T hT ψ w hT0] at hz
  unfold T centeredObservable measuredExpectation at hz
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,inner_sub_right,
    inner_smul_right,ground_expectation_one w hw,mul_one,Complex.sub_re,Complex.ofReal_re] at hz
  exact sub_nonneg.mp hz

theorem original_actual_finite_ground_susceptibility
    [FiniteDimensional ℂ E]
    (A G : E→L[ℂ]E) (hA : A.toLinearMap.IsSymmetric) (hG : G.toLinearMap.IsSymmetric)
    (Ω : E) (hΩ : ‖Ω‖=1) (h0 : A Ω=0) (Δ Λ : ℝ) (hΔ : 0<Δ) (hΛ : 0<Λ)
    (hGap : ∀ q : E, ⟪Ω,q⟫_ℂ=0 → Δ*‖q‖^2≤measuredExpectation A.toLinearMap q)
    (hCut : ∀ i, (hA.eigenvectorBasis rfl).repr
        (centeredObservable G.toLinearMap (measuredExpectation G.toLinearMap Ω) Ω) i≠0 →
      hA.eigenvalues rfl i≤Λ) :
    ∃ (ψ : ℝ→E) (e : ℝ→ℝ), ψ 0=Ω ∧ e 0=0 ∧ DifferentiableAt ℝ ψ 0 ∧
      (∀ᶠ j in 𝓝 (0:ℝ), ‖ψ j‖=1 ∧ actualAffineForce A G j (ψ j)=e j • ψ j ∧
        ∀ w : E, ‖w‖=1 → e j≤measuredExpectation (actualAffineForce A G j) w) ∧
      2*generatorVariance G.toLinearMap Ω/Λ≤deriv (fun j=>measuredExpectation G.toLinearMap (ψ j)) 0 := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hSimple (z : E) (hz : ⟪Ω,z⟫_ℂ=0) (hAz : A z=0) : z=0 := by
    have hg := hGap z hz
    change Δ*‖z‖^2≤(⟪z,A z⟫_ℂ).re at hg
    rw [hAz,inner_zero_right,Complex.zero_re] at hg
    apply norm_eq_zero.mp
    by_contra hn
    have hpos := mul_pos hΔ (sq_pos_of_ne_zero hn)
    exact (not_lt_of_ge hg) hpos
  obtain ⟨ψ,e,hψ0,he0,hψ,he,hn,hE⟩ :=
    original_actual_affine_force_eigenbranch A G hA hG Ω hΩ h0 hSimple
  have hpA (v : E) : 0≤measuredExpectation A.toLinearMap v := by
    rw [measured_ground_exact_rejection A.toLinearMap hA Ω v h0]
    exact (mul_nonneg hΔ.le (sq_nonneg _)).trans
      (hGap _ (rejectedGround_orthogonal Ω v hΩ))
  have hP : ∀ i, 0≤hA.eigenvalues rfl i := by
    intro i
    let z := hA.eigenvectorBasis rfl i
    have hz : ‖z‖=1 := (hA.eigenvectorBasis rfl).orthonormal.norm_eq_one i
    have heA : A z = (hA.eigenvalues rfl i:ℂ) • z :=
      hA.apply_eigenvectorBasis rfl i
    have hp := hpA z
    change 0≤(⟪z,A z⟫_ℂ).re at hp
    rw [heA,inner_smul_right,ground_expectation_one z hz,mul_one,Complex.ofReal_re] at hp
    exact hp
  refine ⟨ψ,e,hψ0,he0,hψ,?_,original_actual_finite_static_susceptibility
      A G hA hG Ω (deriv ψ 0) hΩ h0 ψ e (deriv e 0) Λ hΛ
      hψ0 he0 hψ.hasDerivAt he.hasDerivAt hn hE hP hCut⟩
  have hφ : ContinuousAt (fun j=>‖Ω-ψ j‖) (0:ℝ) :=
    (continuousAt_const.sub hψ.continuousAt).norm
  have hNear : ∀ᶠ j in 𝓝 (0:ℝ), ‖Ω-ψ j‖<1/2 :=
    hφ.eventually (gt_mem_nhds (by change ‖Ω-ψ 0‖<_; rw [hψ0,sub_self,norm_zero]; norm_num))
  have hsmall : ∀ᶠ j in 𝓝 (0:ℝ), |j| * ‖G‖<Δ/4 := by
    have hv : ContinuousAt (fun j : ℝ=>|j| * ‖G‖) 0 :=
      (continuous_abs.mul continuous_const).continuousAt
    have hh : |(0:ℝ)| * ‖G‖<Δ/4 := by simp [hΔ]
    exact hv.eventually (gt_mem_nhds hh)
  have heNear : ∀ᶠ j in 𝓝 (0:ℝ), |e j|<Δ/4 :=
    he.continuousAt.abs.eventually (gt_mem_nhds (by change |e 0|<_; simp [he0,hΔ]))
  filter_upwards [hn,hE,hNear,hsmall,heNear] with j hj hjE hjN hjS hjR
  exact ⟨hj,hjE,actual_force_ground_near A G hA hG Ω (ψ j) Δ j (e j) hΔ hΩ hj h0 hGap
    hjE hjN hjS hjR⟩

#print axioms original_actual_finite_ground_susceptibility
end SAQG.Quantum.Section07
