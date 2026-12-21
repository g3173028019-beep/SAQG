import Gravity.Section11TemperateChirp
import Foundation.FourierSpectrum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Original all-real-drive, fixed metric identification. Gaussian
regularization is removed against actual Schwartz tests with two
dominated limits; both Fourier and chirp inversion are exact on tempered
distributions. The inferred scalar is allowed to depend on the metric. -/
open MeasureTheory Filter Set FourierTransform
open scoped SchwartzMap TemperedDistribution FourierTransform Topology
namespace SAQG.Sections.Gravity.Section11
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem actual_contact_damped_abel_limit (a x : ℝ) :
    Tendsto (fun ε => contactDamped a ε x) (𝓝[>] (0:ℝ)) (𝓝 (contactChirp (-a) x)) := by
  have C : Continuous (fun ε => contactDamped a ε x) := by
    change Continuous (fun ε : ℝ => Complex.exp (-((ε:ℂ)+(a:ℂ)*Complex.I)*(x:ℂ)^2))
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.add continuous_const).neg.mul continuous_const)
  have E : contactDamped a 0 x = contactChirp (-a) x := by
    unfold contactDamped contactCoefficient contactChirp
    congr 1
    push_cast
    ring
  rw [← E]
  exact C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem original_tempered_contact_chirp_fourier (a : ℝ) (ha : 0<a) :
    𝓕 (contactChirpDistribution (-a)) =
      contactFourierConstant a • contactChirpDistribution (Real.pi^2/a) := by
  ext g
  have L :
      Tendsto (fun ε => ∫ x : ℝ, (𝓕 g) x * contactDamped a ε x)
        (𝓝[>] (0:ℝ)) (𝓝 (∫ x : ℝ, (𝓕 g) x * contactChirp (-a) x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖(𝓕 g) x‖)
      (Eventually.of_forall ?_) ?_ (𝓕 g).integrable.norm (Eventually.of_forall ?_)
    · intro ε
      have DD : Continuous (contactDamped a ε) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.pow 2))
      exact ((𝓕 g).continuous.mul DD).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε e
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (actual_contact_damped_point_bound a ε x e.le)
    · intro x
      exact tendsto_const_nhds.mul (actual_contact_damped_abel_limit a x)
  have R :
      Tendsto (fun ε => ∫ x : ℝ, g x * contactDampedKernel a ε x)
        (𝓝[>] (0:ℝ))
        (𝓝 (∫ x : ℝ, g x * (contactFourierConstant a * contactChirp (Real.pi^2/a) x))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖g x‖*(Real.pi/a)^(1/2:ℝ))
      (Eventually.of_forall ?_) ?_ (g.integrable.norm.mul_const _) (Eventually.of_forall ?_)
    · intro ε
      have DD : Continuous (contactDampedKernel a ε) := by
        change Continuous (fun x : ℝ =>
          ((Real.pi:ℂ)/contactCoefficient a ε)^(1/2:ℂ) *
            Complex.exp (-((2*Real.pi*x:ℝ):ℂ)^2/(4*contactCoefficient a ε)))
        fun_prop
      exact (g.continuous.mul DD).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε e
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (actual_contact_damped_kernel_uniform_bound a ε x ha e.le)
        (norm_nonneg _)
    · intro x
      rw [← original_chirp_fourier_closed_shape a x ha]
      exact tendsto_const_nhds.mul
        ((actual_contact_damped_kernel_closed_cont a x ha).tendsto.mono_left nhdsWithin_le_nhds)
  have same : (fun ε => ∫ x : ℝ, (𝓕 g) x * contactDamped a ε x) =ᶠ[𝓝[>] 0]
      (fun ε => ∫ x : ℝ, g x * contactDampedKernel a ε x) := by
    filter_upwards [self_mem_nhdsWithin] with ε e
    have H := SAQG.Foundation.FourierSpectrum.fourier_integral_pairing
      (⇑g) (contactDamped a ε) g.integrable (actual_contact_damped_integrable a ε e)
    rw [← SchwartzMap.fourier_coe g,original_real_drive_gaussian_damped_fourier a ε e] at H
    exact H
  have E := tendsto_nhds_unique_of_eventuallyEq L R same
  have READ (a : ℝ) (f : 𝓢(ℝ,ℂ)) :
      contactChirpDistribution a f = ∫ x : ℝ, f x * contactChirp a x := rfl
  rw [TemperedDistribution.fourier_apply,READ]
  change _ = contactFourierConstant a * (contactChirpDistribution (Real.pi^2/a)) g
  rw [READ]
  rw [E,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem original_contact_real_drive_frequency_is_exact
    (ħ ρ j : ℝ) (hħ : 0<ħ) (hρ : 0<ρ) :
    contactChirp (Real.pi^2/(ρ/(2*ħ))) (-j/(2*Real.pi*ħ)) =
      Complex.exp (((j^2/(2*ħ*ρ):ℝ):ℂ) * Complex.I) := by
  unfold contactChirp
  congr 2
  norm_cast
  field_simp [Real.pi_pos.ne']

theorem original_contact_total_drive_identifies_constant_tempered_weight
    (a : ℝ) (ha : 0<a) (W : 𝓢'(ℝ,ℂ)) (Z₀ : ℂ)
    (E : 𝓕 (TemperedDistribution.smulLeftCLM ℂ (contactChirp (-a)) W) =
      Z₀ • contactChirpDistribution (Real.pi^2/a)) :
    W = (Z₀/contactFourierConstant a) • contactChirpDistribution 0 := by
  let c := contactFourierConstant a
  have C : c≠0 := contact_fourier_constant_nonzero a ha
  have X : 𝓕 (TemperedDistribution.smulLeftCLM ℂ (contactChirp (-a)) W) =
      𝓕 ((Z₀/c) • contactChirpDistribution (-a)) := by
    rw [E,fourier_smul,original_tempered_contact_chirp_fourier a ha,smul_smul,
      div_mul_cancel₀ _ C]
  have D := congrArg (fun S : 𝓢'(ℝ,ℂ) => 𝓕⁻ S) X
  simp only [fourierInv_fourier_eq] at D
  have idPhase : contactChirp (-a) * contactChirp a = fun _ => (1:ℂ) := by
    funext x
    change contactChirp (-a) x*contactChirp a x=1
    unfold contactChirp
    rw [← Complex.exp_add]
    have H : (((-a*x^2:ℝ):ℂ)*Complex.I) + (((a*x^2:ℝ):ℂ)*Complex.I)=0 := by
      push_cast
      ring
    rw [H,Complex.exp_zero]
  have twice := congrArg (TemperedDistribution.smulLeftCLM ℂ (contactChirp a)) D
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
    (contact_chirp_temperate (-a)) (contact_chirp_temperate a), idPhase,
    TemperedDistribution.smulLeftCLM_const, one_smul, map_smul] at twice
  refine twice.trans (congrArg ((Z₀/c) • ·) ?_)
  ext g
  simp only [TemperedDistribution.smulLeftCLM_apply_apply,contactChirpDistribution,
    Function.HasTemperateGrowth.toTemperedDistribution_apply,
    SchwartzMap.smulLeftCLM_apply_apply (contact_chirp_temperate a),smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with x
  have U : contactChirp (-a) x * contactChirp a x = 1 := congrFun idPhase x
  rw [show contactChirp 0 x=1 by simp [contactChirp]]
  calc
    _ = g x*(contactChirp (-a) x * contactChirp a x) := by ring
    _ = _ := by rw [U]

end
end SAQG.Sections.Gravity.Section11

#print axioms SAQG.Sections.Gravity.Section11.original_tempered_contact_chirp_fourier
#print axioms SAQG.Sections.Gravity.Section11.original_contact_real_drive_frequency_is_exact
#print axioms SAQG.Sections.Gravity.Section11.original_contact_total_drive_identifies_constant_tempered_weight
