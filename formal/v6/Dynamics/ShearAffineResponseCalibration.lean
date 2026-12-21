import Dynamics.ShearAffineRightDifference
import Dynamics.MixedPairMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! §15.5 the two genuinely different moving prescriptions use the
same static H on the same actual two-load rectangle. The zero-momentum
right responses are differentiated under the original joint integrals
with the exact finite-frame bound from ShearAffineRightDifference. -/
namespace SAQG.Full.Dynamics
open Matrix MeasureTheory Set Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator BigOperators Interval ENNReal
noncomputable section
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev AffineExposureArg := (ℝ×ℝ)×(ℝ×ℝ)

def affineExposureLaw (a b : ℝ) : Measure AffineExposureArg :=
  (exposureMeasure a b).prod (parameterMeasure.prod parameterMeasure)

private def affineClosedBox (a b : ℝ) : Set AffineExposureArg :=
  (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)

private theorem affine_exposure_closed_support (a b : ℝ) :
    ∀ᵐ q ∂affineExposureLaw a b, q∈affineClosedBox a b := by
  let _ := parameter_probability
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  unfold affineExposureLaw affineClosedBox
  have S : MeasurableSet (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_Icc.prod measurableSet_Icc).prod S)).2
  filter_upwards [exposure_support_inner a b] with q T
  have E : ∀ᵐ p ∂(parameterMeasure.prod parameterMeasure), p∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
    apply (Measure.ae_prod_iff_ae_ae S).2
    filter_upwards [parameter_ae] with u U
    filter_upwards [parameter_ae] with v V
    exact ⟨⟨U.1.le,U.2.le⟩,⟨V.1.le,V.2.le⟩⟩
  filter_upwards [E] with p Q
  exact ⟨⟨⟨T.1.1.le,T.1.2⟩,⟨T.2.1.le,T.2.2⟩⟩,Q⟩

private theorem affine_box_integrable (a b : ℝ) (f : AffineExposureArg→ℝ)
    (F : ContinuousOn f (affineClosedBox a b)) :
    Integrable f (affineExposureLaw a b) := by
  have K : IsCompact (affineClosedBox a b) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  unfold affineExposureLaw exposureMeasure parameterMeasure
  rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict]
  exact (F.integrableOn_compact K).mono_set (Set.prod_mono
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

def affineMovingTransfer (H₀ A B : @AffinePairMat ι) (x a b c : ℝ) (τ : ℝ×ℝ→ℝ) (z : ℝ) : ℝ :=
  c*∫ q,affinePairWork (affineLoadedMass H₀ A B x q.1) A B q.2.1 (τ q.2*z) 1 ∂affineExposureLaw a b

def affineMovingPairParameter (p : ℝ×ℝ) : ℝ := parameterFraction p.1
def affineInterpolatedParameter (p : ℝ×ℝ) : ℝ := parameterFraction p.2

private theorem affine_work_on_box (H₀ A B : @AffinePairMat ι) (x a b : ℝ)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef)
    (r : AffineExposureArg→ℝ) (R : ContinuousOn r (affineClosedBox a b))
    (R0 : ∀ q∈affineClosedBox a b,0≤r q) (n : ℕ) :
    ContinuousOn (fun q=>affinePairWork (affineLoadedMass H₀ A B x q.1) A B q.2.1 (r q) n)
      (affineClosedBox a b) := by
  intro q Q
  have T : (affineLoadedMass H₀ A B x q.1).PosDef :=
    affine_loaded_mass_posDef _ _ _ _ _ H PA PB Q.1.1.1 Q.1.2.1
  have CF : Continuous (fun q : AffineExposureArg=>affineLoadedMass H₀ A B x q.1) := by
    unfold affineLoadedMass
    fun_prop
  have CP : Continuous (fun q : AffineExposureArg=>q.2.1) := continuous_fst.comp continuous_snd
  let p := fun y=>(affineLoadedMass H₀ A B x y.1,y.2.1,r y)
  let g := fun y : (@AffinePairMat ι)×ℝ×ℝ=>affinePairWork y.1 A B y.2.1 y.2.2 n
  have M : ContinuousWithinAt p (affineClosedBox a b) q :=
    CF.continuousWithinAt.prodMk (CP.continuousWithinAt.prodMk (R q Q))
  have E : ContinuousAt g (p q) :=
    continuousAt_affine_pair_work A B n (p q) T Q.2.1 (R0 q Q)
  exact ContinuousAt.comp_continuousWithinAt (f:=p) E M

/-- The same exact static response, not two fitted low-energy constants. -/
theorem affine_moving_models_same_static (H₀ A B : @AffinePairMat ι) (x a b c : ℝ) :
    affineMovingTransfer H₀ A B x a b c affineMovingPairParameter 0 =
      affineMovingTransfer H₀ A B x a b c affineInterpolatedParameter 0 := by
  simp [affineMovingTransfer]

theorem affine_moving_transfer_original_right_derivative
    (H₀ A B : @AffinePairMat ι) (x a b c : ℝ)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef)
    (W : ∀ q∈Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b, ∀ D : (affineLoadedMass H₀ A B x q).PosDef,
      ∀ i j,0≤affineSourceWeight _ A B D i j)
    (τ : ℝ×ℝ→ℝ) (TC : Continuous τ)
    (T0 : ∀ p∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1,0≤τ p) :
    HasDerivWithinAt (affineMovingTransfer H₀ A B x a b c τ)
      (-c*(∫ q,τ q.2*affinePairWork (affineLoadedMass H₀ A B x q.1) A B q.2.1 0 2
        ∂affineExposureLaw a b)) (Ioi 0) 0 := by
  let μ := affineExposureLaw a b
  let HM := fun q : AffineExposureArg=>affineLoadedMass H₀ A B x q.1
  let g := fun z q=>affinePairWork (HM q) A B q.2.1 (τ q.2*z) 1
  let f := fun z q=>affinePairRightDifference (HM q) A B q.2.1 (τ q.2) z
  let B' := fun q : AffineExposureArg=>τ q.2*affinePairWork (HM q) A B q.2.1 0 2
  have T : Continuous (fun q : AffineExposureArg=>τ q.2) := TC.comp continuous_snd
  have ZR (z : ℝ) (Z : 0≤z) : Integrable (g z) μ :=
    affine_box_integrable _ _ _ (affine_work_on_box _ _ _ _ _ _ H PA PB _
      (T.mul continuous_const).continuousOn (fun q Q=>mul_nonneg (T0 q.2 Q.2) Z) 1)
  have I : Integrable B' μ := affine_box_integrable _ _ _
    (T.continuousOn.mul (affine_work_on_box _ _ _ _ _ _ H PA PB _ continuousOn_const (by simp) 2))
  have E : ∀ᵐ q ∂μ,q∈affineClosedBox a b := affine_exposure_closed_support a b
  have D (q : AffineExposureArg) (Q : q∈affineClosedBox a b) : (HM q).PosDef :=
    affine_loaded_mass_posDef _ _ _ _ _ H PA PB Q.1.1.1 Q.1.2.1
  have FG (z : ℝ) : f z = fun q=>(g z q-g 0 q)/z := by
    funext q
    simp [f,g,affinePairRightDifference]
  have FM : ∀ᶠ z in 𝓝[>] (0:ℝ),AEStronglyMeasurable (f z) μ := by
    filter_upwards [self_mem_nhdsWithin] with z Z
    rw [FG]
    exact (((ZR z Z.le).aestronglyMeasurable.aemeasurable.sub
      (ZR 0 le_rfl).aestronglyMeasurable.aemeasurable).div aemeasurable_const).aestronglyMeasurable
  have FB : ∀ᶠ z in 𝓝[>] (0:ℝ),∀ᵐ q ∂μ,‖f z q‖≤B' q := by
    filter_upwards [self_mem_nhdsWithin] with z Z
    filter_upwards [E] with q Q
    exact affine_pair_right_difference_actual_domination _ _ _ (D q Q) _ _ _ Q.2.1
      (T0 _ Q.2) Z (W q.1 Q.1 (D q Q))
  have FL : ∀ᵐ q ∂μ,Tendsto (fun z=>f z q) (𝓝[>] (0:ℝ)) (𝓝 (-B' q)) := by
    filter_upwards [E] with q Q
    exact affine_pair_right_difference_actual_limit _ _ _ (D q Q) _ _ Q.2.1 (T0 _ Q.2)
  have L : Tendsto (fun z=>∫ q,f z q ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫ q,-B' q ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence B' FM FB I FL
  have LC := L.const_mul c
  rw [integral_neg,mul_neg,←neg_mul] at LC
  apply (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ)∉Ioi (0:ℝ) by simp)).2
  apply LC.congr'
  filter_upwards [self_mem_nhdsWithin] with z Z
  rw [FG]
  rw [integral_div,integral_sub (ZR z Z.le) (ZR 0 le_rfl),slope_def_module,sub_zero,smul_eq_mul]
  change c*((_ - _)/z) = z⁻¹*(c*_ - c*_)
  ring

private theorem affine_parameter_mean_one_sixth :
    (∫ u,parameterFraction u ∂parameterMeasure)=1/6 := by
  let F := fun u : ℝ=>u^2/2-u^3/3
  have D (u : ℝ) : HasDerivAt F (parameterFraction u) u := by
    have H := (((hasDerivAt_id u).pow 2).div_const 2).sub (((hasDerivAt_id u).pow 3).div_const 3)
    convert H using 1
    · funext t; rfl
    · norm_num [Pi.pow_apply,id_eq,parameterFraction]; ring
  rw [parameterMeasure,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>D u)
      ((show Continuous parameterFraction from by unfold parameterFraction; fun_prop).intervalIntegrable _ _)]
  norm_num [F]

private theorem affine_first_parameter_moment_factor (H₀ A B : @AffinePairMat ι) (x a b : ℝ)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef)
    (w : ℝ→ℝ) (WC : Continuous w) :
    (∫ q,w q.2.1*
      affinePairWork (affineLoadedMass H₀ A B x q.1) A B q.2.1 0 2 ∂affineExposureLaw a b) =
      ∫ q,affineSourceSlope (affineLoadedMass H₀ A B x q) A B w
        ∂exposureMeasure a b := by
  let _ := parameter_probability
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  let f := fun q : AffineExposureArg=>w q.2.1*
    affinePairWork (affineLoadedMass H₀ A B x q.1) A B q.2.1 0 2
  have C : Continuous (fun q : AffineExposureArg=>w q.2.1) :=
    WC.comp (continuous_fst.comp continuous_snd)
  have I : Integrable f (affineExposureLaw a b) := affine_box_integrable _ _ _
    (C.continuousOn.mul (affine_work_on_box _ _ _ _ _ _ H PA PB _ continuousOn_const (by simp) 2))
  unfold affineExposureLaw at I
  change (∫ q,f q ∂affineExposureLaw a b)=_
  unfold affineExposureLaw
  rw [integral_prod _ I]
  apply integral_congr_ae
  exact .of_forall fun q=>by
    let g := fun u=>w u*affinePairWork (affineLoadedMass H₀ A B x q) A B u 0 2
    have T : (fun p : ℝ×ℝ=>f (q,p)) = fun p=>g p.1*(1:ℝ) := by funext p; simp [f,g]
    change (∫ p : ℝ×ℝ,f (q,p) ∂parameterMeasure.prod parameterMeasure) = _
    rw [T]
    have E := integral_prod_mul (μ:=parameterMeasure) (ν:=parameterMeasure) g (fun _ : ℝ=>(1:ℝ))
    rw [E]
    simp [affineSourceSlope,g]

private theorem affine_interpolated_moment_original_factor (H₀ A B : @AffinePairMat ι) (x a b : ℝ)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef) :
    (∫ q,affineInterpolatedParameter q.2*
      affinePairWork (affineLoadedMass H₀ A B x q.1) A B q.2.1 0 2 ∂affineExposureLaw a b) =
      ∫ q,affineSourceSlope (affineLoadedMass H₀ A B x q) A B (fun _=>1/6)
        ∂exposureMeasure a b := by
  let _ := parameter_probability
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  let f := fun q : AffineExposureArg=>affineInterpolatedParameter q.2*
    affinePairWork (affineLoadedMass H₀ A B x q.1) A B q.2.1 0 2
  have C : Continuous (fun q : AffineExposureArg=>affineInterpolatedParameter q.2) := by
    unfold affineInterpolatedParameter parameterFraction
    fun_prop
  have I : Integrable f (affineExposureLaw a b) := affine_box_integrable _ _ _
    (C.continuousOn.mul (affine_work_on_box _ _ _ _ _ _ H PA PB _ continuousOn_const (by simp) 2))
  unfold affineExposureLaw at I
  change (∫ q,f q ∂affineExposureLaw a b)=_
  unfold affineExposureLaw
  rw [integral_prod _ I]
  apply integral_congr_ae
  exact .of_forall fun q=>by
    let g := fun u=>affinePairWork (affineLoadedMass H₀ A B x q) A B u 0 2
    have T : (fun p : ℝ×ℝ=>f (q,p)) = fun p=>g p.1*parameterFraction p.2 := by
      funext p
      exact mul_comm _ _
    change (∫ p : ℝ×ℝ,f (q,p) ∂parameterMeasure.prod parameterMeasure) = _
    rw [T,integral_prod_mul,affine_parameter_mean_one_sixth]
    unfold affineSourceSlope
    change (∫ u,g u ∂parameterMeasure)*(1/6)=∫ u,(1/6)*g u ∂parameterMeasure
    rw [integral_const_mul,mul_comm]

private theorem affine_fraction_positive (u : ℝ) (U : u∈Icc (0:ℝ) 1) :
    0≤parameterFraction u := mul_nonneg U.1 (sub_nonneg.2 U.2)

/-- Same static data, genuinely different right quadratic
coefficients on every original load rectangle with visible unequal
positive spectral weight. The two candidate laws are exact original
measured resolvents, not arbitrarily postulated coefficient functions. -/
theorem affine_original_moving_models_distinguished
    (H₀ A B : @AffinePairMat ι) (x a b c : ℝ)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef) (C : 0<c)
    (W : ∀ q∈Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b, ∀ D : (affineLoadedMass H₀ A B x q).PosDef,
      ∀ i j,0≤affineSourceWeight _ A B D i j) :
    let p := affineMovingTransfer H₀ A B x a b c affineMovingPairParameter
    let i := affineMovingTransfer H₀ A B x a b c affineInterpolatedParameter
    let μ := exposureMeasure a b
    let γp := -c/2*(∫ q,affineSourceSlope (affineLoadedMass H₀ A B x q) A B parameterFraction ∂μ)
    let γi := -c/2*(∫ q,affineSourceSlope (affineLoadedMass H₀ A B x q) A B (fun _=>1/6) ∂μ)
    p 0=i 0 ∧ HasDerivWithinAt p (2*γp) (Ioi 0) 0 ∧
      HasDerivWithinAt i (2*γi) (Ioi 0) 0 ∧ γi≤γp ∧
      (0<μ {q | affineUnequalEvent (affineLoadedMass H₀ A B x q) A B}→γi<γp ∧ p≠i) := by
  intro p i μ γp γi
  have PC : Continuous affineMovingPairParameter := by unfold affineMovingPairParameter parameterFraction; fun_prop
  have IC : Continuous affineInterpolatedParameter := by unfold affineInterpolatedParameter parameterFraction; fun_prop
  have PH := affine_moving_transfer_original_right_derivative H₀ A B x a b c H PA PB W _ PC
    (fun q Q=>affine_fraction_positive q.1 Q.1)
  have IH := affine_moving_transfer_original_right_derivative H₀ A B x a b c H PA PB W _ IC
    (fun q Q=>affine_fraction_positive q.2 Q.2)
  change HasDerivWithinAt p (-c*(∫ q,parameterFraction q.2.1*
    affinePairWork (affineLoadedMass H₀ A B x q.1) A B q.2.1 0 2 ∂affineExposureLaw a b)) (Ioi 0) 0 at PH
  have WC : Continuous parameterFraction := by unfold parameterFraction; fun_prop
  rw [affine_first_parameter_moment_factor _ _ _ _ _ _ H PA PB _ WC] at PH
  rw [affine_interpolated_moment_original_factor _ _ _ _ _ _ H PA PB] at IH
  have P' : HasDerivWithinAt p (2*γp) (Ioi 0) 0 := by
    convert PH using 1
    unfold γp μ
    ring
  have I' : HasDerivWithinAt i (2*γi) (Ioi 0) 0 := by
    convert IH using 1
    unfold γi μ
    ring
  have E := affine_loaded_source_strict_slope_comparison H₀ A B x a b c H PA PB C W
  refine ⟨affine_moving_models_same_static _ _ _ _ _ _ _,P',I',E.1,fun N=>⟨E.2 N,?_⟩⟩
  intro EQ
  rw [EQ] at P'
  have T := (I'.derivWithin (uniqueDiffWithinAt_Ioi (0:ℝ))).symm.trans
    (P'.derivWithin (uniqueDiffWithinAt_Ioi (0:ℝ)))
  have U : γi<γp := E.2 N
  exact (ne_of_lt (mul_lt_mul_of_pos_left U (by norm_num : (0:ℝ)<2))) T

/-- The true varying common mass offset changes the same affine
squared matrix by zI before the momentum-parameter choice. -/
theorem affine_common_offset_equal_unscaled_transfer (H₀ A B : @AffinePairMat ι)
    (x a b c z : ℝ) :
    affineMovingTransfer H₀ A B x a b c (fun _=>1) z =
      affineMovingTransfer H₀ A B (x+z) a b c affineMovingPairParameter 0 := by
  unfold affineMovingTransfer
  simp only [one_mul,mul_zero]
  apply congrArg (fun q : ℝ=>c*q)
  apply integral_congr_ae
  exact .of_forall fun q=>by
    change affinePairWork (affineLoadedMass H₀ A B x q.1) A B q.2.1 z 1 =
      affinePairWork (affineLoadedMass H₀ A B (x+z) q.1) A B q.2.1 0 1
    unfold affinePairWork
    have E : affineLoadedMass H₀ A B (x+z) q.1=affineLoadedMass H₀ A B x q.1+z•1 := by
      unfold affineLoadedMass
      rw [add_smul]
      abel
    have P : affinePairEnd (affineLoadedMass H₀ A B x q.1+z•1) q.2.1 0 =
        affinePairEnd (affineLoadedMass H₀ A B x q.1) q.2.1 z := by
      rw [affine_pair_end_actual_common_offset,zero_add]
    rw [E,P]

/-- The same actual static common-offset response, not a fitted offset
dependent on the dynamical branch. Its right derivative fixes the
absolute source rigid reference F′/12. -/
theorem affine_original_static_offset_right_derivative
    (H₀ A B : @AffinePairMat ι) (x a b c : ℝ)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef)
    (W : ∀ q∈Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b, ∀ D : (affineLoadedMass H₀ A B x q).PosDef,
      ∀ i j,0≤affineSourceWeight _ A B D i j) :
    HasDerivWithinAt (fun z=>affineMovingTransfer H₀ A B (x+z) a b c affineMovingPairParameter 0)
      (-c*(∫ q,affineSourceSlope (affineLoadedMass H₀ A B x q) A B (fun _=>1)
        ∂exposureMeasure a b)) (Ioi 0) 0 := by
  have T := affine_moving_transfer_original_right_derivative H₀ A B x a b c H PA PB W
    (fun _=>1) continuous_const (by simp)
  have E : affineMovingTransfer H₀ A B x a b c (fun _=>1) =
      fun z=>affineMovingTransfer H₀ A B (x+z) a b c affineMovingPairParameter 0 :=
    funext (affine_common_offset_equal_unscaled_transfer H₀ A B x a b c)
  rw [E,affine_first_parameter_moment_factor H₀ A B x a b H PA PB (fun _=>1) continuous_const] at T
  exact T

theorem affine_original_gamma_compares_to_measured_offset
    (H₀ A B : @AffinePairMat ι) (x a b c : ℝ)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef) (C : 0<c)
    (W : ∀ q∈Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b, ∀ D : (affineLoadedMass H₀ A B x q).PosDef,
      ∀ i j,0≤affineSourceWeight _ A B D i j) :
    let μ := exposureMeasure a b
    let F := fun z=>affineMovingTransfer H₀ A B (x+z) a b c affineMovingPairParameter 0
    let d := -c*(∫ q,affineSourceSlope (affineLoadedMass H₀ A B x q) A B (fun _=>1) ∂μ)
    let γ := -c/2*(∫ q,affineSourceSlope (affineLoadedMass H₀ A B x q) A B parameterFraction ∂μ)
    HasDerivWithinAt F d (Ioi 0) 0 ∧ d/12≤γ ∧
      (0 < μ {q | affineUnequalEvent (affineLoadedMass H₀ A B x q) A B} → d/12 < γ) := by
  intro μ F d γ
  have Q (q : ℝ×ℝ) :
      affineSourceSlope (affineLoadedMass H₀ A B x q) A B (fun _=>1/6) =
        (1/6)*affineSourceSlope (affineLoadedMass H₀ A B x q) A B (fun _=>1) := by
    unfold affineSourceSlope
    rw [←integral_const_mul]
    simp
  have E : -c/2*(∫ q,affineSourceSlope (affineLoadedMass H₀ A B x q) A B (fun _=>1/6) ∂μ)=d/12 := by
    simp_rw [Q]
    rw [integral_const_mul]
    unfold d
    ring
  have K := affine_loaded_source_strict_slope_comparison H₀ A B x a b c H PA PB C W
  change (-c/2*(∫ q,affineSourceSlope (affineLoadedMass H₀ A B x q) A B (fun _=>1/6) ∂μ)) ≤ γ ∧
    (0 < μ {q | affineUnequalEvent (affineLoadedMass H₀ A B x q) A B} →
      (-c/2*(∫ q,affineSourceSlope (affineLoadedMass H₀ A B x q) A B (fun _=>1/6) ∂μ)) < γ) at K
  rw [E] at K
  exact ⟨affine_original_static_offset_right_derivative _ _ _ _ _ _ _ H PA PB W,K⟩

/-- When the common measured static inertia is positive, both genuine
moving laws carry the same massless residue. The claimed pole readback
is an exact right limit of the actual propagators, not their definition. -/
theorem affine_original_moving_models_same_massless_residue
    (H₀ A B : @AffinePairMat ι) (x a b c : ℝ)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef) (C : 0<c)
    (W : ∀ q∈Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b, ∀ D : (affineLoadedMass H₀ A B x q).PosDef,
      ∀ i j,0≤affineSourceWeight _ A B D i j)
    (F : 0<affineMovingTransfer H₀ A B x a b c affineMovingPairParameter 0) :
    let p := affineMovingTransfer H₀ A B x a b c affineMovingPairParameter
    let i := affineMovingTransfer H₀ A B x a b c affineInterpolatedParameter
    Tendsto (fun z=>z*(z*p z)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 ((p 0)⁻¹)) ∧
      Tendsto (fun z=>z*(z*i z)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 ((p 0)⁻¹)) := by
  intro p i
  obtain ⟨E,PH,IH,_,_⟩ := affine_original_moving_models_distinguished H₀ A B x a b c H PA PB C W
  have Fp : 0<p 0 := F
  have L (f : ℝ→ℝ) (Hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (p 0))) :
      Tendsto (fun z=>z*(z*f z)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 ((p 0)⁻¹)) := by
    apply (Hf.inv₀ Fp.ne').congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z Z
    rw [_root_.mul_inv_rev,mul_left_comm z,mul_inv_cancel₀ Z.ne',mul_one]
  have Hpi : p 0=i 0 := E
  refine ⟨L p PH.continuousWithinAt,L i ?_⟩
  rw [Hpi]
  exact IH.continuousWithinAt

#print axioms affine_moving_models_same_static
#print axioms affine_moving_transfer_original_right_derivative
#print axioms affine_original_moving_models_distinguished
#print axioms affine_original_moving_models_same_massless_residue
#print axioms affine_original_gamma_compares_to_measured_offset
end
end SAQG.Full.Dynamics
