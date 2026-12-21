import Gravity.Section27ActualTracePoincare
import Gravity.Section27ActualPhysicalDirichletAE

/-! Original §27 contrast equation on the actual quiet area: the
source is literally P minus its physical quiet-area mean, with the
weak equation over the physical Dirichlet completion. Only the
four tagged native local estimates are passed through the dispatch
interface; no global solution, trace, or energy equality is an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
open Set Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace
namespace SAQG.Full.Gravity.ProductScreen

local instance weakAssemblyMeasure : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance weakAssemblyBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

def ActualNativeBoxDispatch : Prop :=
  ∀ (p : FourCoreScreen) (W : ActualNativeBoxAt p),
    ActualIsOriginalBox W → ActualNativeBoxPoincare W

theorem actual_physical_quiet_mean_numerator (P : ActualContinuousHeight) :
    WeakEnergy.areaMeanNumerator actualFourCoreQuietArea (actualHeightEmbedding P)/
      actualFourCoreQuietArea.real univ=quietMean actualFourCoreQuietArea P := by
  rw [actual_height_embedding_area_mean_numerator]
  rfl

theorem actual_physical_centered_pulse_ae (P : ActualContinuousHeight) :
    ⇑(WeakEnergy.centeredSource actualFourCoreQuietArea (actualHeightEmbedding P))=ᵐ[actualFourCoreQuietArea]
      (fun x=>P x-quietMean actualFourCoreQuietArea P) := by
  let μ := actualFourCoreQuietArea
  let p := actualHeightEmbedding P
  let c := quietMean μ (P : FourCoreScreen→ℝ)
  rw [WeakEnergy.centeredSource,actual_physical_quiet_mean_numerator P]
  filter_upwards [Lp.coeFn_sub p (c • WeakEnergy.ones μ),Lp.coeFn_smul c (WeakEnergy.ones μ),
    Lp.coeFn_const (p:=2) (μ:=μ) (c:=(1:ℝ)),actual_height_embedding_represents_height P] with x h h₁ h₂ h₃
  change (p-c • WeakEnergy.ones μ) x=p x-(c • WeakEnergy.ones μ) x at h
  change (c • WeakEnergy.ones μ) x=c*(WeakEnergy.ones μ) x at h₁
  change (WeakEnergy.ones μ) x=1 at h₂
  change p x=P x at h₃
  rw [h,h₁,h₂,h₃,mul_one]

theorem actual_quiet_mean_zero_contrast_completed_atlas
    (dispatch : ActualNativeBoxDispatch) (F : ℝ) (hF : 0<F) (P : ActualContinuousHeight) :
    ∃ J : Finset FourCoreScreen,∃ W : ∀ p : J,ActualNativeBoxAt p.val,
      ∃ hCov : ∀ p,∃ i : J,p∈(W i).tracePatch.region,
      let μ := actualFourCoreQuietArea
      let d := actualLinearCovectorTrace (fun p=>(W p).tracePatch) hCov
      let E := WeakEnergy.completedMeanZero μ actualSmoothHeightL2Core d
      (∀ u v : actualSmoothHeightL2Core,
        (fun x=>⟪d u x,d v x⟫_ℝ)=ᵐ[μ] actualPhysicalDirichletPair u v) ∧
      (∃! z : E,
        (∫ x,(WeakEnergy.potential μ actualSmoothHeightL2Core d z) x ∂μ)=0 ∧
        ∀ v : E,
          F*(∫ x,⟪(WeakEnergy.energyGradient μ actualSmoothHeightL2Core d z) x,
                    (WeakEnergy.energyGradient μ actualSmoothHeightL2Core d v) x⟫_ℝ ∂μ)=
            ∫ x,(P x-quietMean μ P)*(WeakEnergy.potential μ actualSmoothHeightL2Core d v) x ∂μ) := by
  classical
  obtain ⟨J,hJn,W,hTags,hCover,hCov⟩ := actual_four_core_finite_tagged_covector_atlas
  refine ⟨J,W,hCov,fun u v=>actual_tagged_trace_physical_energy_pair_ae
    (fun i : J=>i.val) W hTags hCov u v,?_⟩
  let μ := actualFourCoreQuietArea
  let d := actualLinearCovectorTrace (fun p=>(W p).tracePatch) hCov
  let E := WeakEnergy.completedMeanZero μ actualSmoothHeightL2Core d
  let p := WeakEnergy.centeredSource μ (actualHeightEmbedding P)
  have hLocal : ∀ i,ActualNativeBoxPoincare (W i) := fun i=>dispatch i.val (W i) (hTags i)
  obtain ⟨z,hz,hu⟩ := actual_nested_atlas_mean_zero_weak_inverse J hJn W hCover hCov hLocal F hF p
  have hFrc (v : E) :
      (∫ x,p x*(WeakEnergy.potential μ actualSmoothHeightL2Core d v) x ∂μ)=
        ∫ x,(P x-quietMean μ P)*(WeakEnergy.potential μ actualSmoothHeightL2Core d v) x ∂μ := by
    apply integral_congr_ae
    filter_upwards [actual_physical_centered_pulse_ae P] with x hx
    exact congrArg (fun r : ℝ=>r*(WeakEnergy.potential μ actualSmoothHeightL2Core d v) x) hx
  refine ⟨z,⟨WeakEnergy.actual_completed_potential_zero_mean μ _ _ z,
    fun v=>(hz v).trans (hFrc v)⟩,fun q hq=>?_⟩
  exact hu q (fun v=>(hq.2 v).trans (hFrc v).symm)

#print axioms actual_physical_quiet_mean_numerator
#print axioms actual_physical_centered_pulse_ae
#print axioms actual_quiet_mean_zero_contrast_completed_atlas
end SAQG.Full.Gravity.ProductScreen
end
