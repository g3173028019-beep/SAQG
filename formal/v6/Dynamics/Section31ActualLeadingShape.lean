import Dynamics.Section31ActualSpectralSum
import Dynamics.Section31ActualFirstLip
import Dynamics.MovingShearEdgeOptical

/-! Lift the exact first-edge jet to §31's literal physical pointwise
held pair response and identify its coefficient with the original
loaded-projector curvature. No bare RN representative assumption. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredFirstBranch SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Release.FirstBandProfile
open MovingShearEdgeOptical MovingShearFirstOptical MovingShearCentred Section16PoleOnset
open Set Filter MeasureTheory Asymptotics
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_first_window_shape_jet
    (S : SpectralPort ι) (B : BaseFirstTwo S) (M x a b δ : ℝ)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (BB : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    let lo := 4*lowest S x
    let r := actualMatterSlope S B x
    let r' := measuredCurvatureSum S x X
    let K := fun s=>pairLipValue (clampedRepresentative S x a b) M s ((s-lo)/2)
    (fun h : ℝ=>
      (-2*(K (lo+h)).im)/poleTraceDensity S M x a b X A.le BB.le (lo+h)-
        (1+(r'/(10*r^2))*h)) =O[𝓝[>] (0:ℝ)] (fun h=>h^2) := by
  intro lo r r' K
  let hi := firstWindowUpper S B x a b X
  let hi' := window S B x a b X
  let p := (Ioo lo hi').piecewise (density (firstPairRatio S B x) lo)
    (spectralDensity (mixedExposureShearMeasure S x a b δ X D G))
  have L : 0<lo := by
    have Y : 0<lowest S x := by rw [lowest_eq S x X]; exact (loadedPort S _ _).positive _
    unfold lo
    positivity
  have H : lo<hi := actual_first_comparison_window_nonempty S B x a b X A BB hv hDist
  have U : hi≤hi' := min_le_left _ _
  have J := (original_moving_optical_edge_jet S B M x a b δ M0 X A BB D G hv hDist).2.2
  have R := (actual_matter_spectral_sum_right S B x X hv hDist).1
  have R' := (original_moving_optical_edge_jet S B M x a b δ M0 X A BB D G hv hDist).1
  have ER : -2*chartWeight S B x*higherReturn S x X 0 = r' :=
    (R'.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans (R.derivWithin (uniqueDiffWithinAt_Ici x))
  apply J.congr' _ (Eventually.of_forall fun _=>rfl)
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 H)] with h T
  have W : lo+h∈Ioo lo hi := ⟨by linarith [T.1],by linarith [T.2]⟩
  have W' : lo+h∈Ioo lo hi' := ⟨W.1, W.2.trans_le U⟩
  have C : p (lo+h) = density (firstPairRatio S B x) lo (lo+h) :=
    Set.piecewise_eq_of_mem _ _ _ W'
  have G' : clampedPairAbsorption p M (lo+h) = -2*(K (lo+h)).im := by
    calc
      _ = clampedPairAbsorption (density (firstPairRatio S B x) lo) M (lo+h) := by
        unfold clampedPairAbsorption
        rw [C]
      _ = _ := (density_normalization _ lo M (lo+h) L W.1).trans
        (actual_pair_first_window_lip_profile S B M x a b δ (lo+h) M0 X A BB D G hv hDist W).2.symm
  change clampedPairAbsorption p M (lo+h)/poleTraceDensity S M x a b X A.le BB.le (lo+h)-
    (1+((-2*chartWeight S B x*higherReturn S x X 0)/(10*r^2))*h)=_
  rw [ER,G']

#print axioms actual_first_window_shape_jet
end
end SAQG.Full.Dynamics.Section31
