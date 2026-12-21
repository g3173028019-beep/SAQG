import Dynamics.ShearCommutingDensityMeasure

/-! Identify the literal printed rho with the real representative of the
same measured diagonal inertia (not with a new spectral measure).
Use finiteness of the *proved total measure* for almost-everywhere
Fubini across the square-root singularity. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 700000

variable {ι : Type*} [Fintype ι]

def printedCommutingRho (m : ι→ℝ) (M x a b s : ℝ) : ℝ :=
  M*∑ i, (commutingThreeHalves s (m i+x+a+b)+commutingThreeHalves s (m i+x)-
    commutingThreeHalves s (m i+x+a)-commutingThreeHalves s (m i+x+b))

omit [Fintype ι] in
private theorem diagonal_density_joint (m : ι→ℝ) (M x : ℝ) (i : ι) :
    Measurable (fun p : ℝ×(ℝ×ℝ)=>commutingPairDensity M (commutingControlMass m x i p.2) p.1) := by
  unfold commutingPairDensity commutingControlMass oneBranchPairDensity pairDiscriminant
  apply Measurable.ite
  · exact measurableSet_lt (by fun_prop) measurable_fst
  · fun_prop
  · exact measurable_const

theorem actual_commuting_rho_printed_ae (m : ι→ℝ) (M x a b δ : ℝ) (M0 : 0<M)
    (X : 0≤x) (A : 0≤a) (B : 0≤b) (D : 0<δ) (G : ∀ i,δ≤m i) :
    ∀ᵐ s : ℝ ∂volume, 0<s →
      2*Real.pi*s^2*(actualCommutingDensity m M x a b s).toReal=
        printedCommutingRho m M x a b s := by
  classical
  let P := commutingPhysicalShear m M x a b δ M0.le X D G
  let _ : IsFiniteMeasure P.mu := P.finite
  let μ := exposureMeasure a b
  let _ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  let W := M/(8*Real.pi)
  have W0 : 0<W := by unfold W; positivity
  let F := actualCommutingDensity m M x a b
  have FM : Measurable F := by
    unfold F actualCommutingDensity
    exact Finset.measurable_sum _ (fun i _ => (diagonal_density_joint m M x i).lintegral_prod_right')
  have Ffin : (∫⁻ s,F s ∂volume)≠∞ := by
    have E := withDensity_apply (μ:=(volume : Measure ℝ)) F (MeasurableSet.univ : MeasurableSet (univ : Set ℝ))
    rw [Measure.restrict_univ] at E
    rw [←E]
    change (volume.withDensity (actualCommutingDensity m M x a b)) univ≠∞
    rw [←actual_commuting_same_measure_density m M x a b δ M0.le X D G]
    exact measure_ne_top P.mu univ
  filter_upwards [ae_lt_top FM Ffin] with s SF hs
  let d (i : ι) (q : ℝ×ℝ) := commutingPairDensity M (commutingControlMass m x i q) s
  have dd (i : ι) : Measurable (d i) :=
    (diagonal_density_joint m M x i).comp (measurable_const.prodMk measurable_id)
  have db (i : ι) : (∫⁻ q,d i q ∂μ)<∞ := by
    have J : (∫⁻ q,d i q ∂μ)≤F s :=
      Finset.single_le_sum (f:=fun i=>∫⁻ q,d i q ∂μ) (fun _ _=>bot_le) (Finset.mem_univ i)
    exact J.trans_lt SF
  have df (i : ι) : ∀ᵐ q ∂μ, d i q<∞ := ae_lt_top (dd i) (db i).ne
  have I (i : ι) : Integrable (fun q=>(d i q).toReal) μ :=
    (integrable_toReal_iff (dd i).aemeasurable ((df i).mono fun _ H=>H.ne)).2 (db i).ne
  have Eq (i : ι) :
      (fun q=>2*Real.pi*s^2*(d i q).toReal) =ᵐ[μ]
        fun q=>W*commutingDensityElement s (commutingControlMass m x i q) := by
    filter_upwards [exposure_support_inner a b] with q Q
    have Y : 0<commutingControlMass m x i q := by
      unfold commutingControlMass
      linarith [G i,Q.1.1,Q.2.1]
    exact commuting_pair_density_literal_rho M _ s M0.le Y
  have J (i : ι) : Integrable (fun q=>commutingDensityElement s (commutingControlMass m x i q)) μ := by
    have K : Integrable (fun q=>W*commutingDensityElement s (commutingControlMass m x i q)) μ :=
      ((I i).const_mul (2*Real.pi*s^2)).congr (Eq i)
    apply (K.const_mul W⁻¹).congr
    exact .of_forall fun q=>by
      dsimp only
      rw [←mul_assoc,inv_mul_cancel₀ W0.ne',one_mul]
  have H (i : ι) : 2*Real.pi*s^2*(∫⁻ q,d i q ∂μ).toReal =
      W*(∫ u in (0:ℝ)..a,∫ v in (0:ℝ)..b,commutingDensityElement s (m i+x+u+v)) := by
    rw [←integral_toReal (dd i).aemeasurable (df i),←integral_const_mul,
      integral_congr_ae (Eq i),integral_const_mul]
    unfold μ exposureMeasure at *
    rw [integral_prod _ (J i),intervalIntegral.integral_of_le A]
    apply congrArg (fun r : ℝ=>W*r)
    apply integral_congr_ae
    exact .of_forall fun u=>(intervalIntegral.integral_of_le B).symm
  change 2*Real.pi*s^2*(∑ i, ∫⁻ q,d i q ∂μ).toReal=_
  rw [ENNReal.toReal_sum (fun i _=>(db i).ne),Finset.mul_sum]
  simp_rw [H]
  rw [←Finset.mul_sum]
  exact actual_commuting_density_all_levels m M s x a b hs A B

#print axioms actual_commuting_rho_printed_ae
end
end SAQG.Full.Dynamics
