import Gravity.Section09MovingPathGerm

/-! The actual zero-extended target-split displacement has its own
physical derivative equal to the target share, not to the unrestricted
target or to a post-solve multiplied displacement. -/
noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {L : Site H} {O : Set H}

theorem Valid.original_split_correction_zero_off_transported_support
    (a : L.Valid O) [DecidablePred (·∈O)] (Φ : H→H) (hΦ : Continuous Φ)
    (e : Fin 4→H→L[ℝ]ℝ) (θ : H→ℝ) (h : H→MaterialSmallMatrix) (m : H→ℝ)
    {q : H} (out : q∉transportedTargetSupport Φ θ) :
    let u := actualMaterialTensorPullback Φ L.d e (targetMetricShare θ h)
    let v := targetMarkShare θ m
    (extendCorrectionByZero O (L.correction u v)=ᶠ[𝓝 q] 0) ∧
      (extendCorrectionByZero O (L.shift u v)=ᶠ[𝓝 q] 0) := by
  intro u v
  have closed := original_transported_target_support_closed Φ hΦ θ
  have Z (x : H) (hx : x∉transportedTargetSupport Φ θ) (hO : x∈O) :
      L.correction u v x=0 ∧ L.shift u v x=0 := by
    have E := original_target_split_inputs_zero_germ Φ hΦ L.d e θ h m hx
    have F := a.zero_supported_correction hO E.1 E.2
    exact ⟨F.1.eq_of_nhds,F.2.eq_of_nhds⟩
  refine ⟨?_,?_⟩
  · filter_upwards [closed.isOpen_compl.mem_nhds out] with x hx
    by_cases hO : x∈O
    · simp [extendCorrectionByZero,hO,(Z x hx hO).1]
    · simp [extendCorrectionByZero,hO]
  · filter_upwards [closed.isOpen_compl.mem_nhds out] with x hx
    by_cases hO : x∈O
    · simp [extendCorrectionByZero,hO,(Z x hx hO).2]
    · simp [extendCorrectionByZero,hO]

private theorem original_path_pullback_metric_germ (p : ChartParameters) (X W Z : H→MovingInput)
    (d : Fin 4→H) (ξ ζ : H→Fin 4→ℝ) (ψ : H→H) (e : Fin 4→H→L[ℝ]ℝ) (q : H)
    (hw : W=ᶠ[𝓝 (ψ q)] Z) (hx : ξ=ᶠ[𝓝 (ψ q)] ζ) (hc : ContinuousAt ζ (ψ q)) :
    (fun t : ℝ=> actualMaterialTensorPullback ψ d e
      (fun y=>actualResponsePathMetric p X W d ξ (t,y)) q)=ᶠ[𝓝 (0:ℝ)]
    (fun t : ℝ=> actualMaterialTensorPullback ψ d e
      (fun y=>actualResponsePathMetric p X Z d ζ (t,y)) q) := by
  have E := original_moving_path_metric_congr_germ p X W Z d ξ ζ hw hx hc
  have T : Tendsto (fun t : ℝ=>(t,ψ q)) (𝓝 (0:ℝ)) (𝓝 ((0:ℝ),ψ q)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  filter_upwards [E.comp_tendsto T] with t ht
  ext i j
  simp only [actualMaterialTensorPullback,Matrix.of_apply]
  change actualResponsePathMetric p X W d ξ (t,ψ q)=actualResponsePathMetric p X Z d ζ (t,ψ q) at ht
  rw [ht]

private theorem original_zero_path_pullback_metric_constant (p : ChartParameters) (X : H→MovingInput)
    (d : Fin 4→H) (ψ : H→H) (e : Fin 4→H→L[ℝ]ℝ) (q : H) (i j : Fin 4) :
    (fun t : ℝ=>actualMaterialTensorPullback ψ d e
      (fun y=>actualResponsePathMetric p X 0 d 0 (t,y)) q i j)=
    (fun _=>actualMaterialTensorPullback ψ d e
      (fun y=>actualResponsePathMetric p X 0 d 0 (0,y)) q i j) := by
  funext t
  simp only [actualMaterialTensorPullback,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [congrFun (original_moving_path_metric_zero_constant p X d (ψ q) a b) t]

theorem Valid.original_target_split_zero_extended_native_rows
    (a : L.Valid O) [DecidablePred (·∈O)] (ψ Φ : H→H) (Φc : Continuous Φ)
    (e : Fin 4→H→L[ℝ]ℝ) (θ : H→ℝ) (h : H→MaterialSmallMatrix) (m : H→ℝ)
    (inside : transportedTargetSupport Φ θ⊆O) (q : H)
    (hd : ∀ i j,e i (L.d j)=if i=j then 1 else 0)
    (hψ : DifferentiableAt ℝ ψ q) (hΦ : DifferentiableAt ℝ Φ (ψ q))
    (plane : RespectsMaterialCoordinatePlane ψ L.d e q)
    (inverse : Φ ∘ ψ =ᶠ[𝓝 q] id)
    (metric : ∀ x∈O,MaterialSmoothRows (actualMaterialTensorPullback Φ L.d e (targetMetricShare θ h)) x)
    (mark : ∀ x∈O,ContDiffAt ℝ ∞ (targetMarkShare θ m) x)
    (sym : ∀ i j,actualMaterialTensorPullback Φ L.d e (targetMetricShare θ h) (ψ q) i j =
      actualMaterialTensorPullback Φ L.d e (targetMetricShare θ h) (ψ q) j i) :
    let u := actualMaterialTensorPullback Φ L.d e (targetMetricShare θ h)
    let v := targetMarkShare θ m
    let W := extendCorrectionByZero O (L.correction u v)
    let ξ := extendCorrectionByZero O (L.shift u v)
    (∀ i j,HasDerivAt (fun t : ℝ=>actualMaterialTensorPullback ψ L.d e
      (fun y=>actualResponsePathMetric L.p L.X W L.d ξ (t,y)) q i j)
      (targetMetricShare θ h q i j) 0) ∧
    HasDerivAt (fun t : ℝ=>actualResponsePathMark L.p L.X W L.d t q) (v q) 0 := by
  intro u v W ξ
  constructor
  · intro i j
    by_cases H : ψ q∈O
    · have ξC : ContinuousAt (L.shift u v) (ψ q) :=
        (contDiffAt_pi.mpr (a.smShift metric (mark _ H) H)).continuousAt
      have G := original_path_pullback_metric_germ L.p L.X W (L.correction u v) L.d ξ
        (L.shift u v) ψ e q (original_extension_by_zero_on_active_germ O a.1 _ H)
        (original_extension_by_zero_on_active_germ O a.1 _ H) ξC
      have D := a.pulled_metric ψ Φ e hd hψ hΦ plane inverse (targetMetricShare θ h) metric mark H sym i j
      change HasDerivAt (fun t : ℝ=>actualMaterialTensorPullback ψ L.d e
        (fun y=>actualResponsePathMetric L.p L.X (L.correction u v) L.d (L.shift u v) (t,y)) q i j)
        (targetMetricShare θ h q i j) 0 at D
      exact D.congr_of_eventuallyEq (G.fun_comp (fun A : MaterialSmallMatrix=>A i j))
    · have outside : ψ q∉transportedTargetSupport Φ θ := fun hq=>H (inside hq)
      have Z := a.original_split_correction_zero_off_transported_support Φ Φc e θ h m outside
      have θ0 : θ q=0 := by
        apply Function.notMem_support.mp
        intro U
        have E : Φ (ψ q)=q := inverse.eq_of_nhds
        apply outside
        exact Or.inl (show Φ (ψ q)∈tsupport θ from E.symm ▸ subset_tsupport _ U)
      have G := original_path_pullback_metric_germ L.p L.X W 0 L.d ξ 0 ψ e q
        Z.1 Z.2 continuousAt_const
      have C₀ : HasDerivAt (fun t : ℝ=>actualMaterialTensorPullback ψ L.d e
          (fun y=>actualResponsePathMetric L.p L.X 0 L.d 0 (t,y)) q i j) 0 0 := by
        rw [original_zero_path_pullback_metric_constant]
        exact hasDerivAt_const _ _
      have Zero : targetMetricShare θ h q i j=0 := by simp [targetMetricShare,θ0]
      rw [Zero]
      exact C₀.congr_of_eventuallyEq (G.fun_comp (fun A : MaterialSmallMatrix=>A i j))
  · by_cases H : q∈O
    · have G := original_moving_path_mark_congr_germ L.p L.X W (L.correction u v) L.d
        (original_extension_by_zero_on_active_germ O a.1 _ H)
      have D := a.mark_derivative metric (mark q H) H
      rw [G]
      exact D
    · have outside : q∉transportedTargetSupport Φ θ := fun hq=>H (inside hq)
      have Z := a.original_split_correction_zero_off_transported_support Φ Φc e θ h m outside
      have θ0 : θ q=0 := Function.notMem_support.mp (fun U=>outside (Or.inr (subset_tsupport _ U)))
      rw [original_moving_path_mark_congr_germ L.p L.X W 0 L.d Z.1]
      have T : (fun t : ℝ=>actualResponsePathMark L.p L.X 0 L.d t q)=
          (fun _=>movingActualMark L.p (actualMovingMarkJet L.X (L.d 3) q)) := by
        funext t
        simp [actualResponsePathMark]
      rw [T]
      simpa [v,targetMarkShare,θ0] using (hasDerivAt_const (0:ℝ)
        (movingActualMark L.p (actualMovingMarkJet L.X (L.d 3) q)))

#print axioms Valid.original_split_correction_zero_off_transported_support
#print axioms Valid.original_target_split_zero_extended_native_rows
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
