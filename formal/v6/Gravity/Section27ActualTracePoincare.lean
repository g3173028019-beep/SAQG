import Gravity.Section27ActualCompactCovectorAtlas
import Gravity.Section27ActualWeightedTraceBound

/-! The actual finite nested atlas and a single shared covector trace
turn true native box inequalities into the exact existing L²
coercivity predicate. The four local box estimates are distinct inputs
to this assembly, not an assumed global estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
open Set Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace
namespace SAQG.Full.Gravity.ProductScreen
open CoverPoincare

local instance tracePoincareMeasure : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance tracePoincareBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

def ActualNativeBoxPoincare {p : FourCoreScreen} (W : ActualNativeBoxAt p) : Prop :=
  ∃ K≥0,∀ u : actualSmoothHeightL2Core,∃ m : ℝ,
    varianceAbout actualFourCoreQuietArea W.testRegion (actualSmoothRepresentative u) m≤
      K*(∫ x in W.energyRegion,actualSinglePatchQuadratic W.tracePatch u x ∂actualFourCoreQuietArea)

private theorem actual_smooth_representative_ae (u : actualSmoothHeightL2Core) :
    ⇑u.val=ᵐ[actualFourCoreQuietArea] actualSmoothRepresentative u := by
  rw [←actual_smooth_representative_embeds u]
  exact actual_height_embedding_represents_height _

private theorem real_lp_norm_sq_integral {X E : Type*} [MeasurableSpace X]
    (μ : Measure X) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : Lp E 2 μ) : ‖f‖^2=∫ x,‖f x‖^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

private theorem actual_smooth_variance_at_zero (u : actualSmoothHeightL2Core)
    (hu : WeakEnergy.areaMeanNumerator actualFourCoreQuietArea u.val=0) :
    varianceAbout actualFourCoreQuietArea univ (actualSmoothRepresentative u)
      (globalPhysicalMean actualFourCoreQuietArea (actualSmoothRepresentative u))=‖u.val‖^2 := by
  have hmean := actual_height_embedding_area_mean_numerator (actualSmoothRepresentative u)
  rw [actual_smooth_representative_embeds u,hu] at hmean
  unfold globalPhysicalMean
  rw [←hmean,zero_div]
  unfold varianceAbout
  rw [Measure.restrict_univ,real_lp_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [actual_smooth_representative_ae u] with x hx
  rw [Real.norm_eq_abs,sq_abs,hx,sub_zero]

private theorem actual_uniform_atlas_square_bound
    (J : Finset FourCoreScreen) (hJn : J.Nonempty) (W : ∀ p : J,ActualNativeBoxAt p.val)
    (hCover : ∀ p,∃ i : J,p∈(W i).testRegion)
    (hTrace : ∀ p,∃ i : J,p∈(W i).tracePatch.region)
    (hLocal : ∀ i, ActualNativeBoxPoincare (W i)) :
    ∃ K≥0,∀ u : actualSmoothHeightL2Core,
      varianceAbout actualFourCoreQuietArea univ (actualSmoothRepresentative u)
        (globalPhysicalMean actualFourCoreQuietArea (actualSmoothRepresentative u)) ≤
          K*‖actualLinearCovectorTrace (fun p=>(W p).tracePatch) hTrace u‖^2 := by
  classical
  let A := fun i : J=>(W i).tracePatch
  let μ := actualFourCoreQuietArea
  let U := fun i : J=>(W i).testRegion
  have Uo (i : J) : IsOpen (U i) := (actual_native_box_test_contains (W i)).1
  have Un (i : J) : (U i).Nonempty := ⟨i.val,(actual_native_box_test_contains (W i)).2⟩
  obtain ⟨anchor,ha⟩ := hJn
  obtain ⟨δ,hd,hPaths⟩ := actual_four_core_finite_open_cover_overlap_paths U Uo Un hCover ⟨anchor,ha⟩
  have μPos : 0<μ.real univ := by
    have h := actual_four_core_quiet_area_open_positive isOpen_univ
      (show (univ : Set FourCoreScreen).Nonempty from ⟨anchor,mem_univ _⟩)
    exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  let K := fun i : J => Classical.choose (hLocal i)
  have hK (i : J) := Classical.choose_spec (hLocal i)
  let C := 2+8*(Fintype.card (↥J):ℝ)^2*(∑ i : J,μ.real (U i))/δ
  have hC : 0≤C := by unfold C; positivity
  let M := (Fintype.card (↥J):ℝ)*(∑ i : J,K i)
  have hM : 0≤M := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun i _=>(hK i).1))
  refine ⟨C*M,mul_nonneg hC hM,fun u=>?_⟩
  let H := actualSmoothRepresentative u
  let E := ∫ x,‖actualLinearCovectorTrace A hTrace u x‖^2 ∂μ
  let m := fun i : J=>Classical.choose ((hK i).2 u)
  let L := fun i : J=>∫ x in (W i).energyRegion,actualSinglePatchQuadratic (A i) u x ∂μ
  have hiH : Integrable H μ :=
    (MemLp.integrable (by norm_num : (1:ℝ≥0∞)≤2) (Lp.memLp u.val)).congr (actual_smooth_representative_ae u)
  have hiH₂ : Integrable (fun x=>(H x)^2) μ := by
    have h := (Lp.memLp u.val).integrable_norm_pow (p:=2) (by decide)
    apply h.congr
    filter_upwards [actual_smooth_representative_ae u] with x hx
    rw [Real.norm_eq_abs,sq_abs,hx]
  have hLocalBound (i : J) :
      varianceAbout μ (U i) H (m i)≤K i*L i := Classical.choose_spec ((hK i).2 u)
  have hB := actual_finite_connected_cover_poincare μ μPos H hiH hiH₂ U
    (fun i=>(Uo i).measurableSet) (ae_of_all _ hCover) m ⟨anchor,ha⟩ (Fintype.card (↥J)) δ hd
    hPaths L K hLocalBound
  have hL (i : J) : L i≤(Fintype.card (↥J):ℝ)*E :=
    actual_single_patch_integral_le_shared_trace A hTrace u i (W i).energyRegion
  have hSum : (∑ i : J,K i*L i)≤M*E := by
    calc
      _ ≤ ∑ i : J,K i*((Fintype.card (↥J):ℝ)*E) :=
        Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hL i) (hK i).1)
      _ = M*E := by rw [←Finset.sum_mul]; unfold M; ring
  have heq : E=‖actualLinearCovectorTrace A hTrace u‖^2 :=
    (real_lp_norm_sq_integral μ (actualLinearCovectorTrace A hTrace u)).symm
  rw [←heq,mul_assoc]
  exact hB.trans (mul_le_mul_of_nonneg_left hSum hC)

theorem actual_nested_atlas_smooth_core_poincare
    (J : Finset FourCoreScreen) (hJn : J.Nonempty) (W : ∀ p : J,ActualNativeBoxAt p.val)
    (hCover : ∀ p,∃ i : J,p∈(W i).testRegion)
    (hTrace : ∀ p,∃ i : J,p∈(W i).tracePatch.region)
    (hLocal : ∀ i, ActualNativeBoxPoincare (W i)) :
    WeakEnergy.SmoothCorePoincare actualFourCoreQuietArea actualSmoothHeightL2Core
      (actualLinearCovectorTrace (fun p=>(W p).tracePatch) hTrace) := by
  let μ := actualFourCoreQuietArea
  let d := actualLinearCovectorTrace (fun p=>(W p).tracePatch) hTrace
  obtain ⟨K,hK,h⟩ := actual_uniform_atlas_square_bound J hJn W hCover hTrace hLocal
  refine ⟨Real.sqrt K,Real.sqrt_nonneg _,?_⟩
  rintro z ⟨⟨u,rfl⟩,hZ⟩
  have hMean : WeakEnergy.areaMeanNumerator μ u.val=0 := hZ
  have hI := h u
  rw [actual_smooth_variance_at_zero u hMean] at hI
  change ‖u.val‖≤Real.sqrt K*‖d u‖
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt hK]
  exact hI

/-- Weak inverse on the same actual scalar core, quiet measure and
constructed shared trace, once all four local box shape cases are
dispatched. This result alone does not supply pointwise regularity or
the separate chart-invariance theorem of the physical energy. -/
theorem actual_nested_atlas_mean_zero_weak_inverse
    (J : Finset FourCoreScreen) (hJn : J.Nonempty) (W : ∀ p : J,ActualNativeBoxAt p.val)
    (hCover : ∀ p,∃ i : J,p∈(W i).testRegion)
    (hTrace : ∀ p,∃ i : J,p∈(W i).tracePatch.region)
    (hLocal : ∀ i, ActualNativeBoxPoincare (W i))
    (F : ℝ) (hF : 0<F) (f : WeakEnergy.HeightL2 actualFourCoreQuietArea) :
    let μ := actualFourCoreQuietArea
    let d := actualLinearCovectorTrace (fun p=>(W p).tracePatch) hTrace
    let E := WeakEnergy.completedMeanZero μ actualSmoothHeightL2Core d
    ∃! z : E, ∀ v : E,
      F*(∫ x,⟪(WeakEnergy.energyGradient μ actualSmoothHeightL2Core d z) x,
                (WeakEnergy.energyGradient μ actualSmoothHeightL2Core d v) x⟫_ℝ ∂μ)=
        ∫ x,f x*(WeakEnergy.potential μ actualSmoothHeightL2Core d v) x ∂μ :=
  WeakEnergy.original_mean_zero_weak_inverse_on_completed_energy _ _ _ F hF
    (actual_nested_atlas_smooth_core_poincare J hJn W hCover hTrace hLocal) f

#print axioms actual_nested_atlas_smooth_core_poincare
#print axioms actual_nested_atlas_mean_zero_weak_inverse
end SAQG.Full.Gravity.ProductScreen
end
