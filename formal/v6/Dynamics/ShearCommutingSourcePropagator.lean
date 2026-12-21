import Dynamics.ShearCommutingSharpInverse
import Dynamics.ShearCommutingRetardedTail

/-! §15.4 equation dsp:free read back in the literal source variable
and for the exact commuting loaded Hessian, not just a measure-valued
notation. Pointwise positivity is above the actual first threshold. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter SAQG.Release SAQG.Release.MeasuredTimelike
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ReleasedAnalyticIdentity
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 780000

variable {ι : Type*} [Fintype ι]

private theorem source_commuting_moving_lip_measurable (p : ℝ→ℝ) (hp : Measurable p) (lo : ℝ) :
    Measurable (fun s=>pairLipValue p (32*Real.pi^2) s ((s-lo)/2)) := by
  let w := weightedSpectralDensity p
  have hw : Measurable w := measurable_id.mul hp
  let r := fun s : ℝ=>(s-lo)/2
  have hr : Measurable r := by unfold r; fun_prop
  have hc : Measurable (fun q : ℝ×ℝ=>
      PrincipalValue.constantCore q.1 (r q.1) (w q.1) q.2) := by
    unfold PrincipalValue.constantCore PrincipalValue.window
    simp_rw [Set.indicator,Set.mem_ofPred_eq]
    exact (hw.comp measurable_fst).ite (measurableSet_lt (by fun_prop)
      (hr.comp measurable_fst)) measurable_const
  have hv : Measurable (fun s : ℝ=>PrincipalValue.principalValue w s (r s)) := by
    unfold PrincipalValue.principalValue
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (((hw.comp measurable_snd).sub hc).div (measurable_snd.sub measurable_fst)).stronglyMeasurable
  have hC := Complex.continuous_ofReal.measurable
  have hi : Measurable (fun s : ℝ=>(↑(Real.pi*w s):ℂ)*Complex.I) :=
    (hC.comp (measurable_const.mul hw)).mul measurable_const
  exact ((hC.comp measurable_id).neg.mul measurable_const).mul ((hC.comp hv).add hi)

private theorem source_commuting_density_measurable (m : ι→ℝ) (M x a b lo : ℝ) :
    Measurable (printedCommutingReleasedDensity m M x a b lo) := by
  unfold printedCommutingReleasedDensity
  have RM : Measurable (printedCommutingRho m M x a b) := by
    unfold printedCommutingRho commutingThreeHalves
    fun_prop
  exact RM.div (measurable_const.mul (Complex.continuous_normSq.measurable.comp
    (source_commuting_moving_lip_measurable _ (printed_commuting_rep_measurable m M x a b) lo)))

theorem source_commuting_released_density_strict (m : ι→ℝ) (M x a b δ s : ℝ) (i₀ : ι)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (G : ∀ i,δ≤m i)
    (S : 4*(m i₀+x)<s) :
    0<printedCommutingReleasedDensity m M x a b (4*(m i₀+x)) s := by
  let lo := 4*(m i₀+x)
  let p := printedCommutingRep m M x a b
  let r := (s-lo)/2
  have L : 0<lo := by unfold lo; linarith [G i₀]
  have S0 : 0<s := L.trans S
  have P : 0<p s := printed_commuting_density_strict_open m M x a b s i₀ M0 A B S0 S
  have R : 0<printedCommutingRho m M x a b s := by
    unfold p printedCommutingRep at P
    rw [ite_eq_left S0] at P
    exact (div_pos_iff_of_pos_right (by positivity)).1 P
  have r0 : 0<r := half_pos (sub_pos.2 S)
  have U : 0<s-r := by unfold r; linarith
  have LI := (actual_commuting_lower_lip m M x a b δ s r M0 X A.le B.le D G r0 U).2
  have N : pairLipValue p (32*Real.pi^2) s r≠0 := by
    intro E
    change -2*(pairLipValue p (32*Real.pi^2) s r).im=_ at LI
    rw [E,Complex.zero_im,mul_zero] at LI
    linarith
  unfold printedCommutingReleasedDensity
  exact div_pos R (mul_pos (by positivity) (Complex.normSq_pos.2 N))

/-- The positive density from the printed propagator fills the whole
open continuum, but gives no separate atom at its true first edge. -/
theorem source_commuting_released_measure_support (m : ι→ℝ) (M x a b δ : ℝ) (i₀ : ι)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (G : ∀ i,δ≤m i) :
    let lo := 4*(m i₀+x)
    let N := ((volume : Measure ℝ).restrict (Ioi lo)).withDensity
      (fun s=>ENNReal.ofReal (printedCommutingReleasedDensity m M x a b lo s))
    N.support=Ici lo ∧ N {lo}=0 := by
  intro lo N
  let ν := (volume : Measure ℝ).restrict (Ioi lo)
  let f := fun s=>ENNReal.ofReal (printedCommutingReleasedDensity m M x a b lo s)
  have FM : Measurable f := ENNReal.measurable_ofReal.comp
    (source_commuting_density_measurable m M x a b lo)
  have fp (s : ℝ) (S : lo<s) : 0<f s :=
    ENNReal.ofReal_pos.2 (source_commuting_released_density_strict m M x a b δ s i₀ M0 X A B D G S)
  have νN : N ≪ ν := withDensity_absolutelyContinuous _ _
  have U : N.support⊆Ici lo := Measure.support_subset_of_isClosed isClosed_Ici
    (νN.ae_le ((ae_restrict_mem (μ:=(volume:Measure ℝ)) (s:=Ioi lo) measurableSet_Ioi).mono
      (fun _ H=>le_of_lt H)))
  have J : Ioi lo⊆N.support := by
    intro s S
    refine (Measure.mem_support_iff_forall s).2 ?_
    intro W WW
    obtain ⟨r,R,RW⟩ := Metric.mem_nhds_iff.1 WW
    let d := min r ((s-lo)/2)
    have d0 : 0<d := lt_min R (half_pos (sub_pos.2 S))
    let C := Metric.ball s d
    have MC : MeasurableSet C := Metric.isOpen_ball.measurableSet
    have Csub : C⊆W := (Metric.ball_subset_ball (min_le_left _ _)).trans RW
    have O : C⊆Ioi lo := by
      intro t T
      have hT : |t-s|<d := by simpa [C,Metric.mem_ball,Real.dist_eq] using T
      have hD : d≤(s-lo)/2 := min_le_right _ _
      have hS : lo<s := S
      exact mem_Ioi.2 (by linarith [(abs_lt.1 hT).1])
    apply lt_of_lt_of_le _ (measure_mono Csub)
    have V : 0<(volume : Measure ℝ) C := by
      unfold C
      rw [Real.volume_ball]
      exact ENNReal.ofReal_pos.2 (by positivity)
    have hν : (ν.restrict C) C=(volume : Measure ℝ) C := by
      rw [Measure.restrict_apply MC,inter_self]
      unfold ν
      rw [Measure.restrict_apply MC,inter_eq_left.2 O]
    change 0<(ν.withDensity f) C
    rw [withDensity_apply _ MC]
    apply (lintegral_pos_iff_support FM).2
    exact (hν.symm ▸ V).trans_le (measure_mono (fun t T=>(fp t (O T)).ne'))
  refine ⟨subset_antisymm U ?_,?_⟩
  · rw [←closure_Ioi]
    exact closure_minimal J Measure.isClosed_support
  · apply νN
    unfold ν
    rw [Measure.restrict_apply (measurableSet_singleton lo)]
    exact measure_mono_null inter_subset_left (by simp : (volume : Measure ℝ) {lo}=0)

variable [Nonempty ι]

/-- The literal physical propagator, including original massless residue,
no instantaneous term, and the exact cutoff and continuum density.
Proves the Bochner integral is genuinely convergent at each claimed z. -/
theorem source_actual_commuting_released_propagator
    (m : ι→ℝ) (M x a b δ : ℝ) (i₀ : ι)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (G : ∀ i,δ≤m i)
    (I : ∀ i,m i₀≤m i) :
    let P := commutingPhysicalShear m M x a b δ M0.le X D G
    let F := commutingGuideF m M x a b
    let lo := 4*(m i₀+x)
    let R := printedCommutingReleasedDensity m M x a b lo
    0<F ∧ ∀ z∈retardedDomain,
      IntegrableOn (fun s : ℝ=>(R s:ℂ)/((s:ℂ)+z)) (Ioi lo) ∧
      (clampedComplex P (32*Real.pi^2) z)⁻¹ =
        ((F:ℂ)*z)⁻¹ + (∫ s in Ioi lo,(R s:ℂ)/((s:ℂ)+z)) := by
  intro P F lo R
  obtain ⟨F0,NR⟩ := actual_commuting_complete_released_optical_measure m M x a b δ i₀ M0 X A B D G I
  refine ⟨F0,fun z Z=>?_⟩
  let μ := (volume : Measure ℝ).restrict (Ioi lo)
  let f := fun s=>ENNReal.ofReal (R s)
  have FM : Measurable f := (source_commuting_density_measurable m M x a b lo).ennreal_ofReal
  have FN : ∀ᵐ s ∂μ, f s<∞ := .of_forall fun _=>ENNReal.ofReal_lt_top
  obtain ⟨H,E⟩ := NR.2 z Z
  change Integrable (fun s : ℝ=>((s:ℂ)+z)⁻¹) (μ.withDensity f) at H
  change (clampedComplex P (32*Real.pi^2) z)⁻¹ =
    ((F:ℂ)*z)⁻¹ + (∫ s : ℝ,((s:ℂ)+z)⁻¹ ∂μ.withDensity f) at E
  have T : (fun s : ℝ=>(f s).toReal • ((s:ℂ)+z)⁻¹)=ᵐ[μ]
      fun s=>(R s:ℂ)/((s:ℂ)+z) := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (s:=Ioi lo) measurableSet_Ioi] with s S
    have Q := source_commuting_released_density_strict m M x a b δ s i₀ M0 X A B D G S
    change (ENNReal.ofReal (R s)).toReal • ((s:ℂ)+z)⁻¹=_
    rw [ENNReal.toReal_ofReal Q.le,Complex.real_smul,div_eq_mul_inv]
  refine ⟨((integrable_withDensity_iff_integrable_smul' FM FN).1 H).congr T,?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul FM FN,integral_congr_ae T] at E
  exact E

/-- The finite physical data themselves choose the first edge. This
assembles the literal quoted propagator, topological support and actual
logarithmic continuum asymptotic using the same printed quotient. -/
theorem source_actual_commuting_released_certificate
    (m : ι→ℝ) (M x a b δ Λ : ℝ) (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤m i) (L : 0<Λ) :
    ∃ i₀ : ι, (∀ i,m i₀≤m i) ∧
      let lo := 4*(m i₀+x)
      let R := printedCommutingReleasedDensity m M x a b lo
      let N := ((volume : Measure ℝ).restrict (Ioi lo)).withDensity (fun s=>ENNReal.ofReal (R s))
      let P := commutingPhysicalShear m M x a b δ M0.le X D G
      let F := commutingGuideF m M x a b
      (N.support=Ici lo ∧ N {lo}=0) ∧
      (0<F ∧ ∀ z∈retardedDomain,
        IntegrableOn (fun s : ℝ=>(R s:ℂ)/((s:ℂ)+z)) (Ioi lo) ∧
        (clampedComplex P (32*Real.pi^2) z)⁻¹ =
          ((F:ℂ)*z)⁻¹+(∫ s in Ioi lo,(R s:ℂ)/((s:ℂ)+z))) ∧
      Tendsto (fun s=>Real.log (s/Λ)^2*R s) atTop
        (𝓝 (16*Real.pi^2/((Fintype.card ι:ℝ)*M*a*b))) := by
  classical
  obtain ⟨i₀,_,I⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  have Im : ∀ i,m i₀≤m i := fun i=>I i (Finset.mem_univ _)
  exact ⟨i₀,Im,source_commuting_released_measure_support m M x a b δ i₀ M0 X A B D G,
    source_actual_commuting_released_propagator m M x a b δ i₀ M0 X A B D G Im,
    actual_commuting_physical_released_density_tail m M x a b δ Λ i₀ M0 X A B D G L⟩

#print axioms source_commuting_released_density_strict
#print axioms source_commuting_released_measure_support
#print axioms source_actual_commuting_released_propagator
#print axioms source_actual_commuting_released_certificate
end
end SAQG.Full.Dynamics
