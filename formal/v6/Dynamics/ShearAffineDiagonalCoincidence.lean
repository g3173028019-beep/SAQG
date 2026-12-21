import Dynamics.ShearAffineResponseCalibration

/-! Original §15.5 line 4534: the two independently defined actual
moving prescriptions agree at every spacelike momentum if the
source has no weight between distinct masses (in particular, for a
diagonal source). The same product load law is kept throughout. -/
namespace SAQG.Full.Dynamics

open Set MeasureTheory Matrix
open scoped ComplexOrder BigOperators

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem affine_work_parameter_independent_of_equal_mass_weights
    (H A B : @AffinePairMat ι) (D : H.PosDef)
    (W : ∀ i j, D.isHermitian.eigenvalues i ≠ D.isHermitian.eigenvalues j →
      affineSourceWeight H A B D i j = 0)
    (u v r : ℝ) (U : u ∈ Icc (0:ℝ) 1) (V : v ∈ Icc (0:ℝ) 1) (R : 0 ≤ r) :
    affinePairWork H A B u r 1 = affinePairWork H A B v r 1 := by
  rw [affine_pair_work_actual_frame H A B D u r U R 1,
    affine_pair_work_actual_frame H A B D v r V R 1]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let l := D.isHermitian.eigenvalues
  let w := affineSourceWeight H A B D i j
  change w*((mix u (l i) (l j)+r)⁻¹)^1 =
    w*((mix v (l i) (l j)+r)⁻¹)^1
  by_cases E : l i = l j
  · have K (t : ℝ) (e : ℝ) : mix t e e = e := by unfold mix; ring
    rw [E,K,K]
  · have J : w = 0 := W i j E
    simp only [J,zero_mul]

theorem actual_affine_diagonal_moving_prescriptions_agree
    (H₀ A B : @AffinePairMat ι) (x a b c z : ℝ) (Z : 0 ≤ z)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef)
    (W : ∀ q ∈ Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b,
      ∀ D : (affineLoadedMass H₀ A B x q).PosDef,
      ∀ i j, D.isHermitian.eigenvalues i ≠ D.isHermitian.eigenvalues j →
        affineSourceWeight (affineLoadedMass H₀ A B x q) A B D i j = 0) :
    affineMovingTransfer H₀ A B x a b c affineMovingPairParameter z =
      affineMovingTransfer H₀ A B x a b c affineInterpolatedParameter z := by
  let μ := affineExposureLaw a b
  let σ : AffineExposureArg ≃ᵐ AffineExposureArg :=
    (MeasurableEquiv.refl (ℝ×ℝ)).prodCongr (MeasurableEquiv.prodComm : (ℝ×ℝ) ≃ᵐ (ℝ×ℝ))
  let I := fun q : AffineExposureArg =>
    affinePairWork (affineLoadedMass H₀ A B x q.1) A B q.2.1
      (affineInterpolatedParameter q.2*z) 1
  let P := fun q : AffineExposureArg =>
    affinePairWork (affineLoadedMass H₀ A B x q.1) A B q.2.1
      (affineMovingPairParameter q.2*z) 1
  let _ : IsFiniteMeasure parameterMeasure := by unfold parameterMeasure; infer_instance
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  have S : MeasurePreserving σ μ μ :=
    (MeasurePreserving.id (exposureMeasure a b)).prod
      (Measure.measurePreserving_swap (μ:=parameterMeasure) (ν:=parameterMeasure))
  have Q : (∫ q, I (σ q) ∂μ) = ∫ q, I q ∂μ := S.integral_comp' I
  have E : P =ᵐ[μ] fun q=>I (σ q) := by
    have AE : ∀ᵐ q ∂μ, q ∈
        (Ioc (0:ℝ) a ×ˢ Ioc (0:ℝ) b) ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
      change ∀ᵐ q ∂(exposureMeasure a b).prod (parameterMeasure.prod parameterMeasure), _
      apply (Measure.ae_prod_iff_ae_ae
        ((measurableSet_Ioc.prod measurableSet_Ioc).prod
          (measurableSet_Icc.prod measurableSet_Icc))).2
      filter_upwards [exposure_support_inner a b] with q T
      have K : ∀ᵐ p ∂parameterMeasure.prod parameterMeasure,
          p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
        apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).2
        filter_upwards [parameter_ae] with u U
        filter_upwards [parameter_ae] with v V
        exact ⟨⟨U.1.le,U.2.le⟩,⟨V.1.le,V.2.le⟩⟩
      exact K.mono fun _ J => ⟨T,J⟩
    filter_upwards [AE] with q T
    have D := affine_loaded_mass_posDef H₀ A B x q.1 H PA PB T.1.1.1.le T.1.2.1.le
    have L : q.1 ∈ Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b :=
      ⟨Ioc_subset_Icc_self T.1.1,Ioc_subset_Icc_self T.1.2⟩
    have PZ : 0 ≤ parameterFraction q.2.1*z :=
      mul_nonneg (mul_nonneg T.2.1.1 (sub_nonneg.mpr T.2.1.2)) Z
    change affinePairWork _ A B q.2.1 (parameterFraction q.2.1*z) 1 =
      affinePairWork _ A B q.2.2 (parameterFraction q.2.1*z) 1
    exact affine_work_parameter_independent_of_equal_mass_weights
      _ A B D (W q.1 L D) _ _ _ T.2.1 T.2.2 PZ
  change c*(∫ q, P q ∂μ) = c*(∫ q, I q ∂μ)
  rw [integral_congr_ae E,Q]

#print axioms actual_affine_diagonal_moving_prescriptions_agree

end
end SAQG.Full.Dynamics
