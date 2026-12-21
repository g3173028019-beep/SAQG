import Quantum.Section07UniformCylinderClock

/-! The true L² packet for the cylinder's actual uniform mounting.
The separately paid guide ground and rail rest remain unchanged; the
kinetic excess is bounded solely by the measured packet width. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open scoped BigOperators InnerProductSpace Matrix
open MeasureTheory Matrix
namespace SAQG.Quantum.Section07
open MatrixClock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem original_actual_uniform_cylinder_packet
    (C : ClockSpec ι) (ρ M Eℓ : ℝ) (ψ : Guide ι) (hψ : ‖ψ‖=1)
    (hCylinder : C.K=(ρ:ℂ) • C.Hg) (hGround : act C.Hg ψ=((M*Eℓ:ℝ):ℂ) • ψ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (hf : ‖f‖=1)
    (hvar : Integrable (fun p=>(p-ρ*M*Eℓ)^2) (actualChargePacketLaw f)) :
    let μ := actualChargePacketLaw f
    let g (p : ℝ) := measuredExpectation (C.energy 0 p).toEuclideanLin ψ-M*Eℓ-C.restEnergy
    Integrable g μ ∧ 0≤(∫ p,g p ∂μ) ∧
      (∫ p,g p ∂μ)≤(∫ p,(p-ρ*M*Eℓ)^2 ∂μ)/(2*C.inertia) := by
  dsimp only
  let μ := actualChargePacketLaw f
  let : IsProbabilityMeasure μ := actual_charge_packet_normalization f hf
  let P₀ := ρ*M*Eℓ
  let g (p : ℝ) := measuredExpectation (C.energy 0 p).toEuclideanLin ψ-M*Eℓ-C.restEnergy
  let b (p : ℝ) := (p-P₀)^2/(2*C.inertia)
  have hK : C.K.toEuclideanLin ψ=(P₀:ℂ) • ψ := by
    rw [hCylinder,map_smul,LinearMap.smul_apply]
    change (ρ:ℂ) • act C.Hg ψ=_
    rw [hGround,smul_smul]
    congr 1
    unfold P₀
    push_cast
    ring
  have hRg (p : ℝ) : g p=measuredExpectation (C.railInGuide p).toEuclideanLin ψ := by
    change measuredExpectation (C.energy 0 p).toEuclideanLin ψ-M*Eℓ-C.restEnergy=_
    have h1 : (1 : Matrix ι ι ℂ).toEuclideanLin=LinearMap.id := by
      ext w : 1
      exact act_one w
    unfold ClockSpec.energy
    simp only [mul_zero,sub_zero,map_add,map_smul,expectation_add_exact,h1,expectation_scalar_exact _ ψ hψ]
    have hQ : measuredExpectation C.Hg.toEuclideanLin ψ=M*Eℓ := by
      change (⟪ψ,act C.Hg ψ⟫_ℂ).re=_
      rw [hGround,inner_smul_right,ground_expectation_one ψ hψ,mul_one,Complex.ofReal_re]
    rw [hQ]
    ring
  have h0 (p : ℝ) : 0≤g p := by
    rw [hRg,original_actual_rail_expectation]
    exact Finset.sum_nonneg fun i _=>mul_nonneg (finite_lever_weights_nonnegative C ψ i)
      (railCost_nonnegative C.inertia C.rateCap _ C.inertia_pos)
  have hb (p : ℝ) : g p≤b p := by
    rw [hRg]
    exact (original_actual_rail_upper_from_mismatch C p ψ).trans_eq (by
      rw [hK,←sub_smul,←Complex.ofReal_sub,norm_smul,hψ,mul_one,Complex.norm_real,
        Real.norm_eq_abs,sq_abs])
  have hv : Integrable (fun p=>(p-P₀)^2) μ := by
    have hh (p : ℝ) : p-ρ*M*Eℓ = p-P₀ := by unfold P₀; ring
    simpa only [hh] using hvar
  have hi : Integrable b μ := hv.div_const _
  have hgC : Continuous g := by
    have hAct : Continuous (fun p=>act (C.energy 0 p) ψ) :=
      act_continuous _ _ (C.energy_continuous 0) continuous_const
    exact ((Complex.continuous_re.comp (continuous_const.inner hAct)).sub continuous_const).sub continuous_const
  have hg : Integrable g μ := hi.mono' hgC.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p=>by rw [Real.norm_eq_abs,abs_of_nonneg (h0 p)]; exact hb p)
  refine ⟨hg,integral_nonneg h0,(integral_mono hg hi hb).trans_eq ?_⟩
  change (∫ p,(p-P₀)^2/(2*C.inertia) ∂μ)=_
  rw [integral_div]

#print axioms original_actual_uniform_cylinder_packet
end SAQG.Quantum.Section07
