import Dynamics.ShearCommutingTransfer
import Dynamics.ShearMeasuredFirstMoment

/-! §15.3: the actual commuting Hessian spectrum has infinite first
moment for nonzero strength and two nondegenerate loads. The proof
uses cancellation of the true loaded squared mass before integration,
rather than importing the separate moving-port first moment. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 465000

variable {ι : Type*}

theorem commuting_single_first_moment_top (m : ι→ℝ) (M x a b δ : ℝ) (i : ι)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (MI : δ≤m i) :
    (∫⁻ s : ℝ, ENNReal.ofReal s ∂commutingSingleMeasure m M x a b i)=∞ := by
  let _ : IsFiniteMeasure parameterMeasure := by unfold parameterMeasure; infer_instance
  have C : 0<commutingCM M := by unfold commutingCM; positivity
  have P : Measurable (commutingShelledPole m x i) := by
    unfold commutingShelledPole commutingControlMass parameterFraction; fun_prop
  have W : Measurable (commutingSampleDensity m M x i) := by
    unfold commutingSampleDensity commutingControlMass; fun_prop
  have PM : Measurable (fun q=>ENNReal.ofReal (commutingShelledPole m x i q)) :=
    ENNReal.measurable_ofReal.comp P
  have WP : Measurable (fun q=>commutingSampleDensity m M x i q*ENNReal.ofReal (commutingShelledPole m x i q)) :=
    W.mul PM
  rw [commutingSingleMeasure,lintegral_map ENNReal.measurable_ofReal P,
    lintegral_withDensity_eq_lintegral_mul _ W PM,commutingSamples]
  change (∫⁻ q : CommutingSample, commutingSampleDensity m M x i q*
    ENNReal.ofReal (commutingShelledPole m x i q) ∂(exposureMeasure a b).prod parameterMeasure)=_
  rw [lintegral_prod _ WP.aemeasurable]
  have H : (fun q : ℝ×ℝ => ∫⁻ u, commutingSampleDensity m M x i (q,u)*
      ENNReal.ofReal (commutingShelledPole m x i (q,u)) ∂parameterMeasure)=ᵐ[exposureMeasure a b]
      fun _ => ∞ := by
    filter_upwards [exposure_support_inner a b] with q Q
    let y := commutingControlMass m x i q
    have Y : 0<y := by unfold y commutingControlMass; linarith [Q.1.1,Q.2.1]
    have E : (fun u => commutingSampleDensity m M x i (q,u)*
      ENNReal.ofReal (commutingShelledPole m x i (q,u))) =ᵐ[parameterMeasure]
      fun u => ENNReal.ofReal (commutingCM M)*ENNReal.ofReal ((parameterFraction u)⁻¹) := by
      filter_upwards [parameter_ae] with u U
      have P0 : 0<parameterFraction u := mul_pos U.1 (sub_pos.2 U.2)
      change ENNReal.ofReal (commutingCM M/y)*ENNReal.ofReal (y/parameterFraction u) = _
      rw [←ENNReal.ofReal_mul (div_nonneg C.le Y.le),←ENNReal.ofReal_mul C.le]
      congr 1
      field_simp [Y.ne',P0.ne']
    rw [lintegral_congr_ae E,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      MeasuredFirstShearMoment.parameter_fraction_inv_diverges,ENNReal.mul_top (ENNReal.ofReal_pos.2 C).ne']
  rw [lintegral_congr_ae H,lintegral_const]
  apply ENNReal.top_mul
  have P0 : 0<exposureMeasure a b univ := by
    unfold exposureMeasure
    rw [←univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ,
      Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero]
    exact ENNReal.mul_pos_iff.2 ⟨ENNReal.ofReal_pos.2 A,ENNReal.ofReal_pos.2 B⟩
  exact P0.ne'

variable [Fintype ι] [Nonempty ι]

theorem actual_full_commuting_first_moment_top (m : ι→ℝ) (M x a b δ : ℝ)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (HM : ∀ i,δ≤m i) :
    (∫⁻ s : ℝ, ENNReal.ofReal s ∂(commutingPhysicalShear m M x a b δ M0.le X D HM).mu)=∞ := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  let f (i : ι) := ∫⁻ s : ℝ, ENNReal.ofReal s ∂commutingSingleMeasure m M x a b i
  have H : f i=∞ := commuting_single_first_moment_top m M x a b δ i M0 X A B D (HM i)
  change (∫⁻ s : ℝ, ENNReal.ofReal s ∂(∑ i,commutingSingleMeasure m M x a b i))=∞
  rw [lintegral_finsetSum_measure]
  change (∑ i,f i)=∞
  exact top_unique (H ▸ Finset.single_le_sum (f:=f) (fun _ _=>bot_le) (Finset.mem_univ i))

theorem actual_full_commuting_first_moment_not_integrable (m : ι→ℝ) (M x a b δ : ℝ)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (HM : ∀ i,δ≤m i) :
    ¬Integrable (fun s : ℝ => s) (commutingPhysicalShear m M x a b δ M0.le X D HM).mu := by
  let P := commutingPhysicalShear m M x a b δ M0.le X D HM
  intro I
  have Q : ∀ᵐ s ∂P.mu, 0≤s := P.gap.mono (fun _ h => P.gap_pos.le.trans h)
  exact ((lintegral_ofReal_ne_top_iff_integrable measurable_id.aestronglyMeasurable Q).2 I)
    (actual_full_commuting_first_moment_top m M x a b δ M0 X A B D HM)

#print axioms actual_full_commuting_first_moment_top
#print axioms actual_full_commuting_first_moment_not_integrable
end
end SAQG.Full.Dynamics
