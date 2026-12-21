import Quantum.Section07Minimum
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The manuscript's non-sharp, normalizable charge packet. Its
actual Born law is taken from an L² function, and integration of
the genuine counted-guide trial gives exactly the added variance cost. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped BigOperators InnerProductSpace Matrix ENNReal
open MeasureTheory InnerProductSpace Matrix
namespace SAQG.Quantum.Section07
open MatrixClock

def actualChargePacketLaw (f : Lp ℂ 2 (volume : Measure ℝ)) : Measure ℝ :=
  volume.withDensity (fun p=>ENNReal.ofReal (‖f p‖^2))

theorem actual_charge_packet_normalization (f : Lp ℂ 2 (volume : Measure ℝ)) (hf : ‖f‖=1) :
    IsProbabilityMeasure (actualChargePacketLaw f) := by
  have hh := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) f
  rw [MeasureTheory.L2.inner_def] at hh
  simp_rw [inner_self_eq_norm_sq_to_K] at hh
  have hnorm : ‖f‖^2 = ∫ p, ‖f p‖^2 := by
    apply Complex.ofReal_injective
    exact (by
      rw [← integral_complex_ofReal]
      push_cast
      exact hh.symm)
  have hm : (∫ p,‖f p‖^2)=1 := by rw [←hnorm,hf,one_pow]
  have hint : Integrable (fun p=>‖f p‖^2) (volume : Measure ℝ) :=
    (Lp.memLp f).integrable_norm_pow (by norm_num)
  constructor
  rw [actualChargePacketLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _=>sq_nonneg _),
    hm,ENNReal.ofReal_one]

variable {N ι : Type*} [Fintype N] [Fintype ι] [DecidableEq N] [DecidableEq ι]

theorem original_actual_shifted_product_mismatch {Δ σ cK : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (Ω : EuclideanSpace ℂ ι) (hΩ : ‖Ω‖=1) (hL : ⟪Ω,S.meanSubtractedLever Ω⟫_ℂ=0)
    (E₀ k I ν Er P : ℝ) (hI : 0<I) (hν : 0<ν) :
    let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
    let Ψ := genuineProductWave (fun _ : N => Ω)
    ‖(P:ℂ) • Ψ-C.K.toEuclideanLin Ψ‖^2 =
      (P-(Fintype.card N : ℝ)*k)^2+(Fintype.card N : ℝ)*‖S.meanSubtractedLever Ω‖^2 := by
  dsimp only
  let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
  let P₀ := (Fintype.card N : ℝ)*k
  let Ψ : CopyWave N ι := genuineProductWave (fun _ : N=>Ω)
  let L := S.meanSubtractedLever
  let W := ∑ j : N,copiedObservable j L Ψ
  have hW (j : N) : ⟪Ψ,copiedObservable j L Ψ⟫_ℂ=0 := by
    dsimp only [Ψ]
    rw [original_copied_operator_on_actual_product,original_product_wave_inner]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Function.update_self]
    exact hL
  have hΨ : ‖Ψ‖=1 := original_product_ground_unit Ω hΩ
  have hs : (P:ℂ) • Ψ-C.K.toEuclideanLin Ψ=(((P-P₀:ℝ):ℂ) • Ψ)+(-W) := by
    rw [actual_occupied_clock_K,countedGuideOperator,LinearMap.add_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,LinearMap.id_apply,Complex.ofReal_sub,sub_smul]
    change (P:ℂ) • Ψ-(W+(P₀:ℂ) • Ψ)=_
    abel
  have horth : ⟪((P-P₀:ℝ):ℂ) • Ψ,-W⟫_ℂ=0 := by
    rw [inner_smul_left,inner_neg_right]
    unfold W
    rw [inner_sum]
    simp_rw [hW]
    simp
  have hp : ‖((P-P₀:ℝ):ℂ) • Ψ + -W‖^2 =
      ‖((P-P₀:ℝ):ℂ) • Ψ‖^2+ ‖-W‖^2 := by
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hs,hp,norm_neg,norm_smul,hΨ,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact congrArg (_ + ·) (original_product_centered_lever_variance Ω hΩ L hL)

theorem occupied_guide_clock_inertia {Δ σ cK : ℝ} (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (E₀ k I ν Er : ℝ) (hI : 0<I) (hν : 0<ν) :
    (actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν).inertia=I := rfl

attribute [local irreducible] originalFibreExcess actualOccupiedGuideClock in
theorem original_actual_normalizable_packet_upper {Δ σ cK : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (hΔ : 0<Δ) (hσ : 0≤σ) (hK : 0≤cK)
    (Ω : EuclideanSpace ℂ ι) (hΩ : ‖Ω‖=1) (hE : S.excessEnergy Ω=0)
    (hL : ⟪Ω,S.meanSubtractedLever Ω⟫_ℂ=0)
    (E₀ k I ν Er : ℝ) (hI : 0<I) (hν : 0<ν)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (hf : ‖f‖=1)
    (hvar : Integrable (fun p=>(p-(Fintype.card N : ℝ)*k)^2) (actualChargePacketLaw f)) :
    let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
    let Ψ := genuineProductWave (fun _ : N => Ω)
    let μ := actualChargePacketLaw f
    let wSq := ∫ p,(p-(Fintype.card N : ℝ)*k)^2 ∂μ
    Integrable (fun p=>originalFibreExcess C E₀ p Ψ) μ ∧
    0≤(∫ p,originalFibreExcess C E₀ p Ψ ∂μ) ∧
    (∫ p,originalFibreExcess C E₀ p Ψ ∂μ) ≤
      ((Fintype.card N : ℝ)*‖S.meanSubtractedLever Ω‖^2+wSq)/(2*I) := by
  dsimp only
  let C := actualOccupiedGuideClock (N:=N) S E₀ k I ν Er hI hν
  let Ψ : CopyWave N ι := genuineProductWave (fun _ : N => Ω)
  let μ := actualChargePacketLaw f
  let : IsProbabilityMeasure μ := actual_charge_packet_normalization f hf
  let P₀ := (Fintype.card N : ℝ)*k
  let V := (Fintype.card N : ℝ)*‖S.meanSubtractedLever Ω‖^2
  let g (p : ℝ) := originalFibreExcess C E₀ p Ψ
  let b (p : ℝ) := (V+(p-P₀)^2)/(2*I)
  have hΨ : ‖Ψ‖=1 := original_product_ground_unit Ω hΩ
  have hG (j : N) : copiedObservable j S.excessEnergy Ψ=0 := by
    rw [original_copied_operator_on_actual_product,hE]
    ext z
    change (∏ i,Function.update (fun _ : N=>Ω) j 0 i (z i))=0
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Function.update_self]
    rfl
  have hw : (∑ j : N,measuredExpectation (copiedObservable j S.excessEnergy) Ψ)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [measuredExpectation,hG,inner_zero_right,Complex.zero_re]
  have h0 (p : ℝ) : 0≤g p :=
    (original_actual_fixed_fibre_charge_selection S hΔ hσ hK E₀ k I ν Er p hI hν Ψ hΨ).1
  have hCI : C.inertia=I := occupied_guide_clock_inertia S E₀ k I ν Er hI hν
  have hv : Integrable (fun p=>(p-P₀)^2) μ := hvar
  have hb (p : ℝ) : g p≤b p := by
    change originalFibreExcess C E₀ p Ψ≤_
    rw [original_occupied_guide_excess_split S E₀ k I ν Er p hI hν Ψ hΨ,hw,zero_add]
    exact (original_actual_rail_upper_from_mismatch C p Ψ).trans_eq
      (by
        rw [original_actual_shifted_product_mismatch S Ω hΩ hL E₀ k I ν Er p hI hν,hCI]
        change ((p-P₀)^2+V)/(2*I)=(V+(p-P₀)^2)/(2*I)
        rw [add_comm])
  have hgb : Integrable b μ := ((integrable_const V).add hvar).div_const (2*I)
  have hgc : Continuous g := (original_continuous_fibre_excess C E₀).comp
    (continuous_id.prodMk continuous_const)
  have hg : Integrable g μ := hgb.mono' hgc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p=>by rw [Real.norm_eq_abs,abs_of_nonneg (h0 p)]; exact hb p)
  refine ⟨hg,integral_nonneg h0,(integral_mono hg hgb hb).trans_eq ?_⟩
  change (∫ p,(V+(p-P₀)^2)/(2*I) ∂μ)=(V+∫ p,(p-P₀)^2 ∂μ)/(2*I)
  rw [integral_div,integral_add (integrable_const V) hv]
  simp

#print axioms actual_charge_packet_normalization
#print axioms original_actual_shifted_product_mismatch
#print axioms original_actual_normalizable_packet_upper
end SAQG.Quantum.Section07
