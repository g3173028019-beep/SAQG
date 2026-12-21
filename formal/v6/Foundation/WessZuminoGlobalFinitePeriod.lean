import Foundation.WessZuminoActualSU2Integer
import Foundation.WessZuminoAmbientExactTransfer
import Foundation.WessZuminoChartCutoffLimit
import Foundation.WessZuminoCompactExactChart
import Foundation.WessZuminoHopfExactComparison
import Foundation.WessZuminoHopfRegularWitness
import Foundation.WessZuminoLeftTranslate
import Foundation.WessZuminoOrdinaryCycle
import Foundation.WessZuminoOrdinaryExactCycle
import Foundation.WessZuminoReal
import Foundation.WessZuminoRegularSheets
import Foundation.WessZuminoRegularValue
import Foundation.WessZuminoSU2ChartCartan
import Foundation.WessZuminoSU2RegularLocalization
import Foundation.WessZuminoSU2Stereo
import Foundation.WessZuminoSignedSheet
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! ### WessZuminoSU2ZeroMassChain -/
/-! Zero-mass test replacement on the actual finite closed SU(2)
matrix simplex chain. The chain is paired with ordinary affine
integrals; the compact primitive is globalized across the puncture,
so no extra or unaccounted boundary condition is imposed. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Set Filter MeasureTheory Function
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

def wzAffineSU2ChartDomain (f : Real4 → Mat3) : Set Space3 :=
  wzOrdinaryExactField f ⁻¹' su2StereoOpen

noncomputable def wzAffineSU2ChartMap (f : Real4 → Mat3) : Space3 → Space3 :=
  su2Stereo ∘ wzOrdinaryExactField f

theorem wzZeroMass_on_actual_SU2_closed_chain {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Fmap : ι → Real4 → Mat3) (hF : ∀ i, ContDiff ℝ 2 (Fmap i))
    (hUnit : ∀ i x, x ∈ wzClosedSimplex3 →
      wzOrdinaryExactField (Fmap i) x ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hNorth : ∀ i x, x ∈ wzClosedSimplex3 →
      su3LastColumn (wzOrdinaryExactField (Fmap i) x) = su3North)
    (owner : ι × Fin 4 → κ) (V : κ → Duffy2 → Mat3)
    (hV : ∀ k, Differentiable ℝ (V k)) (c : ι → ℤ)
    (hTrace : ∀ i j, EqOn (wzGenericDuffyFace (Fmap i) j) (V (owner (i,j))) (Icc (0:Duffy2) 1))
    (hCycle : ∀ k, (∑ a : ι × Fin 4, if owner a = k then c a.1*wzSimplexFaceSign a.2 else 0) = 0)
    (g : Space3 → ℝ) (hg : ContDiff ℝ 1 g) (a b : ℝ) (hab : a < b)
    (hzero : ∀ p : Space3, (¬ ∀ i, p i ∈ Ioo a b) → g p = 0) (hMass : (∫ p,g p) = 0) :
    (∑ i,(c i : ℝ)*∫ x in wzClosedSimplex3 ∩ wzAffineSU2ChartDomain (Fmap i),
      (fderiv ℝ (wzAffineSU2ChartMap (Fmap i)) x).det*g (wzAffineSU2ChartMap (Fmap i) x)) = 0 := by
  classical
  obtain ⟨α,hα,hαc,hAg⟩ := wzCompactChart_zeroMass_exact g hg a b hab hzero hMass
  have hK : IsCompact (tsupport α) := hαc
  obtain ⟨R,hR,hRbd⟩ := hK.isBounded.exists_pos_norm_le
  have hαout (p : Space3) (hp : R < ‖p‖) : α p = 0 := by
    by_contra hn
    exact (not_le_of_gt hp) (hRbd p (subset_tsupport α hn))
  let δ := wzSupportPoleWidth R
  let A := wzAmbientWZPrimitive α δ
  have hA : ContDiff ℝ 1 A := wzAmbientWZPrimitive_contDiff α hα δ (wzSupportPoleWidth_pos R)
  have hStokes := wzOrdinaryExact_closed_chain A hA Fmap hF owner V hV c hTrace hCycle
  have hPiece (i : ι) :
      (∫ x in wzClosedSimplex3,wzOrdinaryExactDensity A (Fmap i) x) =
        ∫ x in wzClosedSimplex3 ∩ wzAffineSU2ChartDomain (Fmap i),
          (fderiv ℝ (wzAffineSU2ChartMap (Fmap i)) x).det*g (wzAffineSU2ChartMap (Fmap i) x) := by
    let U := wzOrdinaryExactField (Fmap i)
    let D := wzAffineSU2ChartDomain (Fmap i)
    let f := wzAffineSU2ChartMap (Fmap i)
    let J (x : Space3) := (fderiv ℝ f x).det*g (f x)
    have hU : ContDiff ℝ 2 U := (hF i).comp wzBarycentric3_contDiff
    have hD : IsOpen D := su2StereoOpen_isOpen.preimage hU.continuous
    have hS : (∫ x in wzClosedSimplex3,wzOrdinaryExactDensity A (Fmap i) x) =
        ∫ x in wzClosedSimplex3,D.indicator J x := by
      apply setIntegral_congr_ae wzClosedSimplex3_isCompact.isClosed.measurableSet
      filter_upwards [wzOpenSimplex3_ae_eq_closed] with x hx hc
      have he := wzAmbientWZPrimitive_exact_on_fibre α hα R hR.le hαout (U x) (hUnit i x hc)
        (hNorth i x hc)
      by_cases hd : x ∈ D
      · have hO : U x ∈ su2StereoOpen := hd
        rw [indicator_of_mem hd]
        change extDeriv A (U x) (fun j => fderiv ℝ U x (spaceBasis j)) =
          (fderiv ℝ f x).det*g (f x)
        have he' : extDeriv A (U x) = (extDeriv α (f x)).compContinuousLinearMap
            (fderiv ℝ su2Stereo (U x)) := by
          rw [if_pos hO] at he
          exact he
        rw [he']
        have hDf : fderiv ℝ f x = (fderiv ℝ su2Stereo (U x)).comp (fderiv ℝ U x) :=
          ((((su2Stereo_contDiffOn 2).contDiffAt (su2StereoOpen_isOpen.mem_nhds hO)).differentiableAt
            (by decide)).hasFDerivAt.comp x
              ((hU.differentiable (by decide) x).hasFDerivAt)).fderiv
        change extDeriv α (f x) (fun j =>
          ((fderiv ℝ su2Stereo (U x)).comp (fderiv ℝ U x)) (spaceBasis j)) = _
        rw [← hDf,wzTopForm_on_linear_frame,hAg]
      · have hO : U x ∉ su2StereoOpen := hd
        rw [indicator_of_notMem hd]
        change extDeriv A (U x) (fun j => fderiv ℝ U x (spaceBasis j)) = 0
        rw [if_neg hO] at he
        rw [show extDeriv A (U x) = 0 from he] <;> simp
    exact hS.trans (setIntegral_indicator hD.measurableSet)
  simpa only [hPiece] using hStokes

end SAQG.Foundation.WessZumino

/-! ### WessZuminoHopfZeroMass -/
/-! The chosen normalization box kills every compact smooth chart
top density of total mass zero for the same reason as the actual
simplex cycle: a compact primitive extends through the omitted pole
and the actual Hopf boundary flux cancels. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory Function
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

theorem wzAmbientPrimitive_pullback_integral (α : WZTwoForm) (hα : ContDiff ℝ 1 α)
    (g : Space3 → ℝ) (hAg : ∀ x, extDeriv α x spaceBasis = g x)
    (R : ℝ) (hR : 0 ≤ R) (hαout : ∀ x, R < ‖x‖ → α x = 0)
    (U : SmoothSU3 Space3) (K : Set Space3) (hK : MeasurableSet K)
    (hN : ∀ x ∈ K, su3LastColumn (U.field x) = su3North) :
    (∫ x in K, extDeriv (wzAmbientWZPrimitive α (wzSupportPoleWidth R)) (U.field x)
      (fun j => fderiv ℝ U.field x (spaceBasis j))) =
      ∫ x in K ∩ su2RegularChartDomain U,
        (fderiv ℝ (su2RegularChartMap U) x).det*g (su2RegularChartMap U x) := by
  classical
  let A := wzAmbientWZPrimitive α (wzSupportPoleWidth R)
  let f := su2RegularChartMap U
  let D := su2RegularChartDomain U
  let J (x : Space3) := (fderiv ℝ f x).det*g (f x)
  have hD : IsOpen D := su2RegularChartDomain_open U
  rw [← setIntegral_indicator hD.measurableSet]
  apply setIntegral_congr_fun hK
  intro x hx
  have he := wzAmbientWZPrimitive_exact_on_fibre α hα R hR hαout (U.field x) (U.unitary_det x) (hN x hx)
  by_cases hd : x ∈ D
  · have hO : U.field x ∈ su2StereoOpen := hd
    rw [indicator_of_mem hd]
    rw [if_pos hO] at he
    have he' : extDeriv A (U.field x) = (extDeriv α (f x)).compContinuousLinearMap
        (fderiv ℝ su2Stereo (U.field x)) := he
    change extDeriv A (U.field x) (fun j => fderiv ℝ U.field x (spaceBasis j)) = J x
    rw [he']
    have hDf : fderiv ℝ f x = (fderiv ℝ su2Stereo (U.field x)).comp (fderiv ℝ U.field x) :=
      ((((su2Stereo_contDiffOn 2).contDiffAt (su2StereoOpen_isOpen.mem_nhds hO)).differentiableAt
        (by decide)).hasFDerivAt.comp x
          ((U.smooth.differentiable (by decide) x).hasFDerivAt)).fderiv
    change extDeriv α (f x) (fun j =>
      ((fderiv ℝ su2Stereo (U.field x)).comp (fderiv ℝ U.field x)) (spaceBasis j)) =
      (fderiv ℝ f x).det*g (f x)
    rw [← hDf,wzTopForm_on_linear_frame,hAg]
  · have hO : U.field x ∉ su2StereoOpen := hd
    rw [indicator_of_notMem hd]
    rw [if_neg hO] at he
    change extDeriv (wzAmbientWZPrimitive α (wzSupportPoleWidth R)) (U.field x)
      (fun j => fderiv ℝ U.field x (spaceBasis j)) = 0
    rw [he] <;> simp

theorem wzZeroMass_on_actual_Hopf (g : Space3 → ℝ) (hg : ContDiff ℝ 1 g)
    (a b : ℝ) (hab : a < b)
    (hzero : ∀ p : Space3, (¬ ∀ i, p i ∈ Ioo a b) → g p = 0) (hMass : (∫ p,g p) = 0) :
    (∫ x in Icc (0:Space3) wzHopfUpper ∩ su2RegularChartDomain hopfSU2,
      (fderiv ℝ (su2RegularChartMap hopfSU2) x).det*g (su2RegularChartMap hopfSU2 x)) = 0 := by
  obtain ⟨α,hα,hαc,hAg⟩ := wzCompactChart_zeroMass_exact g hg a b hab hzero hMass
  have hK : IsCompact (tsupport α) := hαc
  obtain ⟨R,hR,hRbd⟩ := hK.isBounded.exists_pos_norm_le
  have hαout (p : Space3) (hp : R < ‖p‖) : α p = 0 := by
    by_contra hn
    exact (not_le_of_gt hp) (hRbd p (subset_tsupport α hn))
  let A := wzAmbientWZPrimitive α (wzSupportPoleWidth R)
  have hA : ContDiff ℝ 1 A := wzAmbientWZPrimitive_contDiff α hα _ (wzSupportPoleWidth_pos R)
  have hN (x : Space3) : su3LastColumn (hopfSU2.field x) = su3North := by
    rw [hopfSU2_phase_form]
    exact embeddedSU2_lastColumn _ _
  have hExact := wzAmbientPrimitive_pullback_integral α hα g hAg R hR.le hαout
    hopfSU2 (Icc (0:Space3) wzHopfUpper) measurableSet_Icc (fun x _ => hN x)
  rw [← hExact]
  exact wzHopf_exact_form_integral_zero A hA

end SAQG.Foundation.WessZumino

/-! ### WessZuminoHopfNormalizedBump -/
/-! A single true Hopf inverse sheet exists on a whole nonempty open
target neighborhood and carries one fixed sign. Every compact test
of normalized mass supported there integrates to that sign over the
whole original Hopf chart. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Set Filter MeasureTheory Function
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

theorem wzHopfClosedBox_eq_Icc : hopfClosedBox = Icc (0:Space3) wzHopfUpper := by
  ext x
  constructor
  · intro hx
    constructor <;> intro i <;> fin_cases i
    · exact hx.1.1
    · exact hx.2.1.1
    · exact hx.2.2.1
    · exact hx.1.2
    · exact hx.2.1.2
    · exact hx.2.2.2
  · intro hx
    exact ⟨⟨hx.1 0,hx.2 0⟩,⟨hx.1 1,hx.2 1⟩,⟨hx.1 2,hx.2 2⟩⟩

theorem wzHopfOpenBox_isOpen : IsOpen hopfOpenBox :=
  ((isOpen_Ioo.preimage (continuous_apply (0 : Fin 3))).inter
    ((isOpen_Ioo.preimage (continuous_apply (1 : Fin 3))).inter
      (isOpen_Ioo.preimage (continuous_apply (2 : Fin 3)))))

theorem wzHopf_normalized_bump_sign :
    ∃ O : Set Space3, IsOpen O ∧ O.Nonempty ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ g : Space3 → ℝ, Function.support g ⊆ O → (∫ z in O,g z) = 1 →
        (∫ x in Icc (0:Space3) wzHopfUpper ∩ su2RegularChartDomain hopfSU2,
          (fderiv ℝ (su2RegularChartMap hopfSU2) x).det*g (su2RegularChartMap hopfSU2 x)) =
            (ε : ℝ) := by
  classical
  let x₀ := wzHopfWitness
  let f := su2RegularChartMap hopfSU2
  let D := su2RegularChartDomain hopfSU2
  let y := f x₀
  let M := su2StereoInv '' Metric.closedBall y 1
  let K := hopfClosedBox ∩ hopfSU2.field ⁻¹' M
  have hN (x : Space3) : su3LastColumn (hopfSU2.field x) = su3North := by
    rw [hopfSU2_phase_form]
    exact embeddedSU2_lastColumn _ _
  have hOsub : hopfOpenBox ⊆ hopfClosedBox := fun x hx =>
    ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2.1,Ioo_subset_Icc_self hx.2.2⟩
  have hM : IsCompact M := (isCompact_closedBall y (1:ℝ)).image (su2StereoInv_contDiff 0).continuous
  have hK : IsCompact K := by
    change IsCompact (hopfClosedBox ∩ hopfSU2.field ⁻¹' M)
    rw [wzHopfClosedBox_eq_Icc]
    exact isCompact_Icc.inter_right (hM.isClosed.preimage hopfSU2.smooth.continuous)
  have hD : IsOpen D := su2RegularChartDomain_open hopfSU2
  have hf : ContDiffOn ℝ 1 f D := (su2RegularChartMap_smooth hopfSU2).of_le (by decide)
  have hKD : K ⊆ D := by
    intro x hx
    obtain ⟨z,_,hz⟩ := hx.2
    change hopfSU2.field x ∈ su2StereoOpen
    rw [← hz]
    exact su2Stereo_mem_open_of_inv z
  have he₀ : su2StereoInv y = hopfSU2.field x₀ :=
    su2RegularChartMap_northOn hopfSU2 x₀ wzHopfWitness_chart (hN x₀)
  have hx₀ : x₀ ∈ K :=
    ⟨hOsub wzHopfWitness_open,y,Metric.mem_closedBall_self zero_le_one,he₀⟩
  have hUnique (x : Space3) (hx : x ∈ K) (he : f x = y) : x = x₀ := by
    have hx' := su2RegularChartMap_northOn hopfSU2 x (hKD hx) (hN x)
    change su2StereoInv (f x) = hopfSU2.field x at hx'
    rw [he,he₀] at hx'
    exact wzHopfWitness_unique_in_closed x hx.1 hx'.symm
  have hOpen : x₀ ∈ interior K := by
    let T := hopfOpenBox ∩ (D ∩ f ⁻¹' Metric.ball y 1)
    have hT : IsOpen T := wzHopfOpenBox_isOpen.inter
      (hf.continuousOn.isOpen_inter_preimage hD Metric.isOpen_ball)
    have hxT : x₀ ∈ T := by
      refine ⟨wzHopfWitness_open,wzHopfWitness_chart,?_⟩
      change y ∈ Metric.ball y (1:ℝ)
      exact Metric.mem_ball_self (show (0:ℝ)<1 from zero_lt_one)
    apply mem_interior_iff_mem_nhds.2
    refine mem_of_superset (hT.mem_nhds hxT) (fun x hx => ?_)
    exact ⟨hOsub hx.1,f x,Metric.ball_subset_closedBall hx.2.2,
      su2RegularChartMap_northOn hopfSU2 x hx.2.1 (hN x)⟩
  have hreg (x : Space3) (hx : x ∈ K) (he : f x = y) :
      x ∈ interior K ∧ (fderiv ℝ f x).det ≠ 0 := by
    rw [hUnique x hx he]
    exact ⟨hOpen,wzHopfWitness_regular⟩
  obtain ⟨_,O,hO,hy,hSub,S,ε,hS,_,hCover⟩ :=
    wzRegularCompact_exactSheets f D K hD hKD hK hf y (Metric.ball y 1)
      Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one) hreg
  let z₀ : wzRegularPreimage f K y := ⟨x₀,hx₀,rfl⟩
  have hs : (⋃ a, S a) = S z₀ := by
    ext x
    constructor
    · rintro hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      have ea : a = z₀ := Subtype.ext (hUnique a.val a.property.1 a.property.2)
      rwa [ea] at ha
    · exact fun h => mem_iUnion_of_mem z₀ h
  have hCover₀ : K ∩ f ⁻¹' O = S z₀ := hCover.trans hs
  refine ⟨O,hO,⟨y,hy⟩,ε z₀,(hS z₀).2.2.2.2.2.1,?_⟩
  intro g hgs hg
  let L (x : Space3) := fderiv ℝ f x
  let Q (x : Space3) := (L x).det*g (f x)
  have hDet (x : Space3) (hx : x ∈ S z₀) : HasFDerivWithinAt f (L x) (S z₀) x :=
    by
      have hxD : x ∈ D := hKD (interior_subset ((hS z₀).2.2.1 hx))
      have hxF : ContDiffAt ℝ 1 f x := hf.contDiffAt (hD.mem_nhds hxD)
      exact (hxF.differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt
  have hSigned := wzSignedSheet_changeVariables f L (S z₀) O (hS z₀).1.measurableSet
    hDet (hS z₀).2.2.2.1 (hS z₀).2.2.2.2.1 (ε z₀) (hS z₀).2.2.2.2.2.2 g
  rw [hg,mul_one] at hSigned
  change (∫ x in Icc (0:Space3) wzHopfUpper ∩ D,Q x) = (ε z₀ : ℝ)
  rw [← wzHopfClosedBox_eq_Icc,← hSigned,← hCover₀]
  let P := D ∩ f ⁻¹' O
  have hP : IsOpen P := hf.continuousOn.isOpen_inter_preimage hD hO
  have he : (hopfClosedBox ∩ D) ∩ P = K ∩ f ⁻¹' O := by
    ext x
    constructor
    · intro hx
      have hBall : f x ∈ Metric.closedBall y 1 := Metric.ball_subset_closedBall (hSub hx.2.2)
      exact ⟨⟨hx.1.1,f x,hBall,su2RegularChartMap_northOn hopfSU2 x hx.1.2 (hN x)⟩,hx.2.2⟩
    · exact fun hx => ⟨⟨hx.1.1,hKD hx.1⟩,hKD hx.1,hx.2⟩
  rw [← he,← setIntegral_indicator hP.measurableSet]
  have hbox : MeasurableSet hopfClosedBox := by
    rw [wzHopfClosedBox_eq_Icc]
    exact measurableSet_Icc
  apply setIntegral_congr_fun (hbox.inter hD.measurableSet)
  intro x hx
  by_cases hxo : f x ∈ O
  · rw [indicator_of_mem (show x ∈ P from ⟨hx.2,hxo⟩)]
  · rw [indicator_of_notMem (fun hp : x ∈ P => hxo hp.2)]
    have hz : g (f x) = 0 := by
      by_contra hn
      exact hxo (hgs hn)
    change (L x).det*g (f x) = 0
    rw [hz,mul_zero]

end SAQG.Foundation.WessZumino

/-! ### WessZuminoHopfOrdinaryPeriod -/
/-! Pinned Hopf normalization under the actual ordinary Euclidean
volume on its box. This connects the source's checked angular
integral to the same measure used in signed localization and limits. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Set MeasureTheory
open scoped Interval Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem wzHopfOrdinary_cartan_period :
    (∫ x in Icc (0:Space3) wzHopfUpper,
      (cubeDensity hopfSU2 (spaceBasis 0) (spaceBasis 1) (spaceBasis 2) x).re) =
      24*Real.pi^2 := by
  let e : Space3 ≃ᵐ ℝ × Duffy2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let S : Set ℝ := Icc 0 (Real.pi/2)
  let T : Set Duffy2 := Icc 0 (fun _ => 2*Real.pi)
  have hK : e ⁻¹' (S ×ˢ T) = Icc (0:Space3) wzHopfUpper := by
    ext x
    change (x 0 ∈ S ∧ (fun i : Fin 2 => x i.succ) ∈ T) ↔ _
    rw [← wzHopfClosedBox_eq_Icc]
    constructor
    · rintro ⟨h0,hT⟩
      exact ⟨h0,⟨hT.1 0,hT.2 0⟩,⟨hT.1 1,hT.2 1⟩⟩
    · intro h
      refine ⟨h.1,⟨?_,?_⟩⟩
      · intro i; fin_cases i
        · exact h.2.1.1
        · exact h.2.2.1
      · intro i; fin_cases i
        · exact h.2.1.2
        · exact h.2.2.2
  let G (p : ℝ × Duffy2) := 12*Real.sin p.1*Real.cos p.1
  have hCV := he.setIntegral_preimage_emb e.measurableEmbedding G (S ×ˢ T)
  rw [hK] at hCV
  simp_rw [hopfSU2_cubeDensity]
  change (∫ x in Icc (0:Space3) wzHopfUpper,G (e x)) = _
  rw [hCV]
  have hSep := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure Duffy2))
    (fun x => 12*Real.sin x*Real.cos x) (fun _ => (1:ℝ)) S T
  simp only [mul_one] at hSep
  change (∫ z in S ×ˢ T,G z ∂(volume : Measure ℝ).prod (volume : Measure Duffy2)) = _
  rw [hSep]
  have hS : (∫ x in S,12*Real.sin x*Real.cos x) = 6 := by
    have hh : (0:ℝ) ≤ Real.pi/2 := by positivity
    rw [show S = Icc 0 (Real.pi/2) from rfl,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hh]
    have he' (x : ℝ) : 12*Real.sin x*Real.cos x = 12*(Real.sin x*Real.cos x) := by ring
    simp only [he',intervalIntegral.integral_const_mul,integral_sin_mul_cos₁,
      Real.sin_pi_div_two,Real.sin_zero]
    norm_num
  have hT : (∫ z in T,(1:ℝ)) = (2*Real.pi)^2 := by
    rw [setIntegral_const]
    change ((volume : Measure Duffy2) (Icc 0 (fun _ => 2*Real.pi))).toReal • (1:ℝ) = _
    rw [Real.volume_Icc_pi_toReal (fun _ => by positivity)]
    simp [Fin.prod_univ_two,pow_two]
  rw [hS,hT]
  ring

end SAQG.Foundation.WessZumino

/-! ### WessZuminoCompactTestIntegrable -/
/-! Compact chart tests are genuinely integrable on the original
smooth SU(2) source. The potentially singular chart near the omitted
pole causes no integrability assumption: nonzero support forces the
field into the compact image of the inverse chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set Filter MeasureTheory Function
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

theorem wzActualSU2_compactTest_integrable (U : SmoothSU3 Space3)
    (K : Set Space3) (hK : IsCompact K) (hN : ∀ x ∈ K, su3LastColumn (U.field x) = su3North)
    (g : Space3 → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    IntegrableOn
      (fun x => (fderiv ℝ (su2RegularChartMap U) x).det*g (su2RegularChartMap U x))
      (K ∩ su2RegularChartDomain U) := by
  classical
  let f := su2RegularChartMap U
  let D := su2RegularChartDomain U
  let M := su2StereoInv '' tsupport g
  let K' := K ∩ U.field ⁻¹' M
  let Q (x : Space3) := (fderiv ℝ f x).det*g (f x)
  have hK0 : IsCompact (tsupport g) := hgc
  have hM : IsCompact M := hK0.image (su2StereoInv_contDiff 0).continuous
  have hK' : IsCompact K' := hK.inter_right (hM.isClosed.preimage U.smooth.continuous)
  have hKD : K' ⊆ D := by
    intro x hx
    obtain ⟨z,_,hz⟩ := hx.2
    change U.field x ∈ su2StereoOpen
    rw [← hz]
    exact su2Stereo_mem_open_of_inv z
  have hD := su2RegularChartDomain_open U
  have hf : ContDiffOn ℝ 1 f D := (su2RegularChartMap_smooth U).of_le (by decide)
  have hdet : ContinuousOn (fun x => (fderiv ℝ f x).det) D :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hf.fderiv_of_isOpen (m := 0) hD (by decide)).continuousOn)
  have hQ : IntegrableOn Q K' :=
    ((hdet.mul (hg.comp_continuousOn hf.continuousOn)).mono hKD).integrableOn_compact hK'
  have hInd : Integrable (K'.indicator Q) := hQ.integrable_indicator hK'.isClosed.measurableSet
  have hEq : EqOn (K'.indicator Q) Q (K ∩ D) := by
    intro x hx
    by_cases hx' : x ∈ K'
    · rw [indicator_of_mem hx']
    · rw [indicator_of_notMem hx']
      have hg0 : g (f x) = 0 := by
        by_contra hn
        have hs : f x ∈ tsupport g := subset_tsupport g hn
        exact hx' ⟨hx.1,f x,hs,su2RegularChartMap_northOn U x hx.2 (hN x hx.1)⟩
      simp [Q,hg0]
  exact hInd.integrableOn.congr_fun hEq (hK.isClosed.measurableSet.inter hD.measurableSet)

end SAQG.Foundation.WessZumino

/-! ### WessZuminoCompactTestComparison -/
/-! One actual integer compares every compact smooth chart test on
the original closed embedded-SU(2) chain to the same test on the
explicit Hopf box. The integer comes from a common normalized
genuine test and Hopf's actual single inverse branch, while zero-mass
differences cancel by the checked compact exact-form transfer. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Set Filter MeasureTheory Function
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

noncomputable def wzSU2ChartPair (U : SmoothSU3 Space3) (K : Set Space3) (h : Space3 → ℝ) : ℝ :=
  ∫ x in K ∩ su2RegularChartDomain U,
    (fderiv ℝ (su2RegularChartMap U) x).det*h (su2RegularChartMap U x)

theorem wzSU2ChartPair_submul (U : SmoothSU3 Space3) (K : Set Space3) (hK : IsCompact K)
    (hN : ∀ x ∈ K, su3LastColumn (U.field x) = su3North)
    (h g : Space3 → ℝ) (hh : Continuous h) (hg : Continuous g)
    (hhc : HasCompactSupport h) (hgc : HasCompactSupport g) (C : ℝ) :
    wzSU2ChartPair U K (fun x => h x-C*g x) = wzSU2ChartPair U K h-C*wzSU2ChartPair U K g := by
  let G := su2RegularChartMap U
  let H (x : Space3) := (fderiv ℝ G x).det*h (G x)
  let J (x : Space3) := (fderiv ℝ G x).det*g (G x)
  let D := K ∩ su2RegularChartDomain U
  have hD := hK.isClosed.measurableSet.inter (su2RegularChartDomain_open U).measurableSet
  have hH : IntegrableOn H D := wzActualSU2_compactTest_integrable U K hK hN h hh hhc
  have hJ : IntegrableOn J D := wzActualSU2_compactTest_integrable U K hK hN g hg hgc
  calc
    _ = ∫ x in D, H x-C*J x := by
      apply setIntegral_congr_fun hD
      intro x _
      change (fderiv ℝ G x).det*(h (G x)-C*g (G x)) = _
      unfold H J
      ring
    _ = _ := by rw [integral_sub hH (hJ.const_mul C),integral_const_mul]; rfl

theorem wzCompactTest_has_open_bounding_box (f : Space3 → ℝ) (hf : HasCompactSupport f) :
    ∃ a b : ℝ, a < b ∧ ∀ p : Space3, (¬∀ i, p i ∈ Ioo a b) → f p = 0 := by
  have hc : IsCompact (tsupport f) := hf
  obtain ⟨R,hR,hRbd⟩ := hc.isBounded.exists_pos_norm_le
  refine ⟨-R-1,R+1,by linarith,?_⟩
  intro p hp
  by_contra hn
  have hnorm := hRbd p (subset_tsupport f hn)
  apply hp
  intro i
  have habs : |p i| ≤ R := by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm p i).trans hnorm
  obtain ⟨hl,hr⟩ := abs_le.mp habs
  exact ⟨by linarith,by linarith⟩

theorem wzActualSU2_closed_chain_compact_test_comparison
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Fmap : ι → SmoothSU3 Real4) (hNorth : ∀ i x, x ∈ wzClosedSimplex3 →
      su3LastColumn (wzOrdinaryExactField (Fmap i).field x) = su3North)
    (owner : ι × Fin 4 → κ) (V : κ → Duffy2 → Mat3)
    (hV : ∀ k, Differentiable ℝ (V k)) (c : ι → ℤ)
    (hTrace : ∀ i j, EqOn (wzGenericDuffyFace (Fmap i).field j) (V (owner (i,j))) (Icc (0:Duffy2) 1))
    (hCycle : ∀ k, (∑ a : ι × Fin 4, if owner a = k then c a.1*wzSimplexFaceSign a.2 else 0) = 0) :
    ∃ m : ℤ, ∀ h : Space3 → ℝ, ContDiff ℝ 1 h → HasCompactSupport h →
      (∑ i,(c i : ℝ)*wzSU2ChartPair
          (pullbackSmoothSU3 (Fmap i) su3Barycentric3 wzBarycentric3_contDiff)
          wzClosedSimplex3 h) =
        (m : ℝ)*wzSU2ChartPair hopfSU2 (Icc (0:Space3) wzHopfUpper) h := by
  classical
  let U (i : ι) := pullbackSmoothSU3 (Fmap i) su3Barycentric3 wzBarycentric3_contDiff
  let Gap : Set Space3 := Icc (0:Space3) wzHopfUpper
  let S (h : Space3 → ℝ) := ∑ i,(c i : ℝ)*wzSU2ChartPair (U i) wzClosedSimplex3 h
  let H (h : Space3 → ℝ) := wzSU2ChartPair hopfSU2 Gap h
  obtain ⟨O,hO,hOne,ε,hε,hRef⟩ := wzHopf_normalized_bump_sign
  obtain ⟨B,hB,hBne,hBO,g,hg,hgc,hgs,hgB,m,hm⟩ :=
    wzActualSU2Family_localizedInteger U hNorth c O hO hOne
  have hg' : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hm' : S g = (m : ℝ) := hm
  have hgsO : Function.support g ⊆ O := hgs.trans hBO
  have hgR : (∫ x,g x) = 1 := by
    rw [← hgB]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      by_contra hn
      exact hx (hgs hn))).symm
  have hgO : (∫ x in O,g x) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      by_contra hn
      exact hx (hgsO hn)),hgR]
  have hRef' : H g = (ε : ℝ) := hRef g hgsO hgO
  refine ⟨m*ε,?_⟩
  intro h hh hhc
  let C : ℝ := ∫ x,h x
  let d (x : Space3) := h x-C*g x
  have hdc : HasCompactSupport d := hhc.sub (HasCompactSupport.mul_left (f := fun _ => C) hgc)
  have hdd : ContDiff ℝ 1 d := hh.sub (contDiff_const.mul hg')
  obtain ⟨a,b,hab,hout⟩ := wzCompactTest_has_open_bounding_box d hdc
  have hi : Integrable h (volume : Measure Space3) := hh.continuous.integrable_of_hasCompactSupport hhc
  have hgi : Integrable g (volume : Measure Space3) := hg.continuous.integrable_of_hasCompactSupport hgc
  have hMass : (∫ x,d x) = 0 := by
    unfold d
    rw [integral_sub hi (hgi.const_mul C),integral_const_mul,hgR,mul_one]
    exact sub_self _
  have hS0 : S d = 0 := wzZeroMass_on_actual_SU2_closed_chain
    (fun i => (Fmap i).field) (fun i => (Fmap i).smooth)
    (fun i x _ => (Fmap i).unitary_det (su3Barycentric3 x)) hNorth owner V hV c hTrace hCycle d hdd a b hab hout hMass
  have hH0 : H d = 0 := wzZeroMass_on_actual_Hopf d hdd a b hab hout hMass
  have hNH (x : Space3) : su3LastColumn (hopfSU2.field x) = su3North := by
    rw [hopfSU2_phase_form]
    exact embeddedSU2_lastColumn _ _
  have hHS : H d = H h-C*H g :=
    wzSU2ChartPair_submul hopfSU2 Gap isCompact_Icc (fun x _ => hNH x)
      h g hh.continuous hg.continuous hhc hgc C
  have hlin (i : ι) :
      wzSU2ChartPair (U i) wzClosedSimplex3 d =
        wzSU2ChartPair (U i) wzClosedSimplex3 h-C*wzSU2ChartPair (U i) wzClosedSimplex3 g :=
    wzSU2ChartPair_submul (U i) wzClosedSimplex3 wzClosedSimplex3_isCompact (hNorth i)
      h g hh.continuous hg.continuous hhc hgc C
  have hSL : S d = S h-C*S g := by
    unfold S
    simp_rw [hlin,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hSH : S h = (m : ℝ)*C := by rw [hSL,hm'] at hS0; linarith
  have hHH : H h = (ε : ℝ)*C := by rw [hHS,hRef'] at hH0; linarith
  have hε' : (ε : ℝ)^2 = 1 := by rcases hε with hε | hε <;> norm_num [hε]
  change S h = ((m*ε : ℤ) : ℝ)*H h
  rw [hSH,hHH,Int.cast_mul,mul_assoc,← mul_assoc (ε : ℝ),← pow_two,hε',one_mul]

end SAQG.Foundation.WessZumino

/-! ### WessZuminoSU2CartanLimit -/
/-! Remove actual exhausting compact cutoffs on the original finite affine
and Hopf domains. The Jacobian involves the proper oriented differential
of the genuine matrix field; the omitted pole must have null preimage. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory Function
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

noncomputable def wzSU2Cartan (U : SmoothSU3 Space3) (x : Space3) : ℝ :=
  (cubeDensity U (spaceBasis 0) (spaceBasis 1) (spaceBasis 2) x).re

theorem wzSU2Cartan_continuous (U : SmoothSU3 Space3) : Continuous (wzSU2Cartan U) :=
  Complex.reCLM.continuous.comp (cubeDensity_contDiff_one U _ _ _).continuous

theorem su2ActualCartan_jacobian_at (U : SmoothSU3 Space3) (x : Space3)
    (hN : ∀ᶠ y in 𝓝 x, su3LastColumn (U.field y) = su3North)
    (hD : x ∈ su2RegularChartDomain U) :
    wzSU2Cartan U x =
      (fderiv ℝ (su2RegularChartMap U) x).det*su2StereoCartanDensity (su2RegularChartMap U x) := by
  let f := su2RegularChartMap U
  let L := fderiv ℝ f x
  have hO := (su2RegularChartDomain_open U).mem_nhds hD
  have heq : (su2StereoInv ∘ f) =ᶠ[𝓝 x] U.field := by
    filter_upwards [hN,hO] with z hz hd
    exact su2RegularChartMap_northOn U z hd hz
  have hAt : ContDiffAt ℝ 2 f x := (su2RegularChartMap_smooth U).contDiffAt hO
  have hfx : HasFDerivAt f L x := (hAt.differentiableAt (by decide)).hasFDerivAt
  have hinv := ((su2StereoInv_contDiff 2).differentiable (by decide) (f x)).hasFDerivAt
  have hU := (hinv.comp x hfx).congr_of_eventuallyEq heq.symm
  have hD' := hU.fderiv
  have hE : su2StereoInv (f x) = U.field x := heq.self_of_nhds
  have hCur (v : Space3) : current U x v = current su2StereoField (f x) (L v) := by
    unfold current invField dM
    rw [hD']
    change star (U.field x)*fderiv ℝ su2StereoInv (f x) (L v) =
      star (su2StereoInv (f x))*fderiv ℝ su2StereoInv (f x) (L v)
    rw [hE]
  simp only [wzSU2Cartan,cubeDensity,hCur]
  exact wzActualCartan_real_on_jacobian su2StereoField L (f x)

noncomputable def wzSU2ExhaustingCartanTest (n : ℕ) (x : Space3) : ℝ :=
  wzExhaustingChartBump n x * su2StereoCartanDensity x

theorem wzSU2ExhaustingCartanTest_smooth (n : ℕ) :
    ContDiff ℝ 1 (wzSU2ExhaustingCartanTest n) :=
  (wzExhaustingChartBump n).contDiff.mul su2StereoCartanDensity_contDiff

theorem wzSU2ExhaustingCartanTest_compact (n : ℕ) :
    HasCompactSupport (wzSU2ExhaustingCartanTest n) :=
  (wzExhaustingChartBump n).hasCompactSupport.mul_right

theorem wzSU2Cartan_cutoff_limit (U : SmoothSU3 Space3) (K O : Set Space3)
    (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K) (hOA : O =ᵐ[volume] K)
    (hN : ∀ x ∈ K, su3LastColumn (U.field x) = su3North)
    (hnull : volume (K \ su2RegularChartDomain U) = 0) :
    Tendsto (fun n => wzSU2ChartPair U K (wzSU2ExhaustingCartanTest n))
      atTop (𝓝 (∫ x in K,wzSU2Cartan U x)) := by
  let D := su2RegularChartDomain U
  let F := su2RegularChartMap U
  have hD : MeasurableSet D := (su2RegularChartDomain_open U).measurableSet
  have hlim := wzOriginalDensity_chartCutoff_limit K D hK hD hnull F
    (su2RegularChartMap_smooth U).continuousOn (wzSU2Cartan U) (wzSU2Cartan_continuous U)
  have he (n : ℕ) : wzSU2ChartPair U K (wzSU2ExhaustingCartanTest n) =
      ∫ x in K, wzChartCutoffDensity D F (wzSU2Cartan U) n x := by
    unfold wzSU2ChartPair wzChartCutoffDensity
    rw [setIntegral_indicator hD]
    have hAE : K ∩ D =ᵐ[volume] O ∩ D := by
      filter_upwards [hOA] with x hx
      exact and_congr hx.symm Iff.rfl
    let L (x : Space3) := (fderiv ℝ F x).det*wzSU2ExhaustingCartanTest n (F x)
    let R (x : Space3) := wzExhaustingChartBump n (F x)*wzSU2Cartan U x
    change (∫ x in K ∩ D,L x) = ∫ x in K ∩ D,R x
    calc
      _ = ∫ x in O ∩ D,L x := setIntegral_congr_set hAE
      _ = ∫ x in O ∩ D,R x := by
        apply setIntegral_congr_fun (hO.measurableSet.inter hD)
        intro x hx
        have hloc : ∀ᶠ y in 𝓝 x, su3LastColumn (U.field y) = su3North :=
          Filter.eventually_of_mem (hO.mem_nhds hx.1) fun y hy => hN y (hOK hy)
        change (fderiv ℝ F x).det*(wzExhaustingChartBump n (F x)*su2StereoCartanDensity (F x)) =
          wzExhaustingChartBump n (F x)*wzSU2Cartan U x
        rw [su2ActualCartan_jacobian_at U x hloc hx.2]
        change _ = wzExhaustingChartBump n (F x)*
          ((fderiv ℝ F x).det*su2StereoCartanDensity (F x))
        ring
      _ = _ := setIntegral_congr_set hAE.symm
  have hall : (fun n => wzSU2ChartPair U K (wzSU2ExhaustingCartanTest n)) =
      fun n => ∫ x in K, wzChartCutoffDensity D F (wzSU2Cartan U) n x := funext he
  rw [hall]
  exact hlim

theorem wzSU2Cartan_simplex_cutoff_limit (U : SmoothSU3 Space3)
    (hN : ∀ x ∈ wzClosedSimplex3, su3LastColumn (U.field x) = su3North)
    (hnull : volume (wzClosedSimplex3 \ su2RegularChartDomain U) = 0) :
    Tendsto (fun n => wzSU2ChartPair U wzClosedSimplex3 (wzSU2ExhaustingCartanTest n))
      atTop (𝓝 (∫ x in wzClosedSimplex3,wzSU2Cartan U x)) :=
  wzSU2Cartan_cutoff_limit U _ _ wzClosedSimplex3_isCompact wzOpenSimplex3_isOpen
    (fun _ hx => ⟨fun i => (hx.1 i).le,hx.2.le⟩) wzOpenSimplex3_ae_eq_closed hN hnull

end SAQG.Foundation.WessZumino

/-! ### WessZuminoSU2UncutPeriod -/
/-! Integer Cartan periods for the actual embedded SU(2) finite smooth
affine simplex cycle with null omitted-pole preimages. The same integer
compares every compact test before passing to the two true uncut
integrals; no limit of unconstrained integer approximants is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

theorem wzHopf_pole_preimage_null :
    volume (Icc (0:Space3) wzHopfUpper \ su2RegularChartDomain hopfSU2) = 0 := by
  have hH : volume {x : Space3 | x 0 = 0} = 0 := by
    simpa [volume_pi] using
      (Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) 0 (0:ℝ))
  refine measure_mono_null ?_ hH
  intro x hx
  have hx0 : 0 ≤ x 0 := hx.1.1 0
  have hxU : x 0 ≤ Real.pi/2 := hx.1.2 0
  have hp : (hopfSU2.field x 0 0).re = 1 := not_not.mp hx.2
  have hp' : Real.cos (x 0)*Real.cos (x 1) = 1 := by
    simpa [hopfSU2_phase_form,embeddedSU2Block,circleMap_zero_re] using hp
  have hc : 0 ≤ Real.cos (x 0) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],hxU⟩
  have h1 : 1 ≤ Real.cos (x 0) := by
    have hle := mul_le_mul_of_nonneg_left (Real.cos_le_one (x 1)) hc
    simpa [hp'] using hle
  change x 0 = 0
  by_contra hn
  have hpos : 0 < x 0 := lt_of_le_of_ne hx0 (Ne.symm hn)
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ))
    (show x 0 ≤ Real.pi by linarith [Real.pi_pos]) hpos
  rw [Real.cos_zero] at hlt
  linarith

theorem wzHopf_cartan_cutoff_limit :
    Tendsto (fun n => wzSU2ChartPair hopfSU2 (Icc (0:Space3) wzHopfUpper)
      (wzSU2ExhaustingCartanTest n)) atTop (𝓝 (24*Real.pi^2)) := by
  let O : Set Space3 := (univ : Set (Fin 3)).pi (fun i => Ioo (0:ℝ) (wzHopfUpper i))
  have hO : IsOpen O := by
    have he : O = ⋂ i : Fin 3, {x : Space3 | x i ∈ Ioo (0:ℝ) (wzHopfUpper i)} := by
      ext x
      simp [O]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  have hOK : O ⊆ Icc (0:Space3) wzHopfUpper := by
    intro x hx
    have hi (i : Fin 3) : x i ∈ Ioo (0:ℝ) (wzHopfUpper i) := hx i (mem_univ i)
    exact ⟨fun i => (hi i).1.le,fun i => (hi i).2.le⟩
  have hOA : O =ᵐ[volume] Icc (0:Space3) wzHopfUpper := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  have hN (x : Space3) : su3LastColumn (hopfSU2.field x) = su3North := by
    rw [hopfSU2_phase_form]
    exact embeddedSU2_lastColumn _ _
  have h := wzSU2Cartan_cutoff_limit hopfSU2 _ O isCompact_Icc hO hOK hOA
    (fun x _ => hN x) wzHopf_pole_preimage_null
  simpa only [wzSU2Cartan,wzHopfOrdinary_cartan_period] using h

theorem wzActualSU2_closed_chain_uncut_integerPeriod_of_nullPole
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Fmap : ι → SmoothSU3 Real4) (hNorth : ∀ i x, x ∈ wzClosedSimplex3 →
      su3LastColumn (wzOrdinaryExactField (Fmap i).field x) = su3North)
    (hnull : ∀ i, volume (wzClosedSimplex3 \ su2RegularChartDomain
      (pullbackSmoothSU3 (Fmap i) su3Barycentric3 wzBarycentric3_contDiff)) = 0)
    (owner : ι × Fin 4 → κ) (V : κ → Duffy2 → Mat3)
    (hV : ∀ k, Differentiable ℝ (V k)) (c : ι → ℤ)
    (hTrace : ∀ i j, EqOn (wzGenericDuffyFace (Fmap i).field j)
      (V (owner (i,j))) (Icc (0:Duffy2) 1))
    (hCycle : ∀ k, (∑ a : ι × Fin 4, if owner a = k then c a.1*wzSimplexFaceSign a.2 else 0) = 0) :
    ∃ m : ℤ, (∑ i,(c i : ℝ)*∫ x in wzClosedSimplex3,
        wzSU2Cartan (pullbackSmoothSU3 (Fmap i) su3Barycentric3 wzBarycentric3_contDiff) x) =
      (m : ℝ)*(24*Real.pi^2) := by
  obtain ⟨m,hm⟩ := wzActualSU2_closed_chain_compact_test_comparison Fmap hNorth owner V hV c hTrace hCycle
  let U (i : ι) := pullbackSmoothSU3 (Fmap i) su3Barycentric3 wzBarycentric3_contDiff
  let H := Icc (0:Space3) wzHopfUpper
  let seq (n : ℕ) : ℝ := ∑ i,(c i : ℝ)*wzSU2ChartPair (U i) wzClosedSimplex3 (wzSU2ExhaustingCartanTest n)
  have hS : Tendsto seq atTop (𝓝 (∑ i,(c i : ℝ)*∫ x in wzClosedSimplex3,wzSU2Cartan (U i) x)) :=
    tendsto_finsetSum Finset.univ (fun i _ =>
      (wzSU2Cartan_simplex_cutoff_limit (U i) (hNorth i) (hnull i)).const_mul (c i : ℝ))
  have hEq : seq = fun n => (m : ℝ)*wzSU2ChartPair hopfSU2 H (wzSU2ExhaustingCartanTest n) := by
    funext n
    exact hm _ (wzSU2ExhaustingCartanTest_smooth n) (wzSU2ExhaustingCartanTest_compact n)
  have hH : Tendsto seq atTop (𝓝 ((m : ℝ)*(24*Real.pi^2))) := by
    rw [hEq]
    exact wzHopf_cartan_cutoff_limit.const_mul (m : ℝ)
  exact ⟨m,tendsto_nhds_unique hS hH⟩

end SAQG.Foundation.WessZumino

/-! ### WessZuminoSU2PoleChart -/
/-! The true SU(2) coordinate domain omits exactly one matrix, and
a genuine left translation places that omitted pole at any chosen
embedded SU(2) value. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem su2StereoOpen_exact (U : Mat3)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hN : su3LastColumn U = su3North) : U ∈ su2StereoOpen ↔ U ≠ 1 := by
  constructor
  · intro h hp
    apply h
    subst U
    change ((1 : Mat3) 0 0).re = 1
    simp
  · intro h hp
    have hp' : (U 0 0).re = 1 := hp
    obtain ⟨z,w,hzw,hUzw⟩ := (su3LastColumn_stabilizer_exact U hU).mp hN
    have hz : z.re = 1 := by simpa [hUzw,embeddedSU2Block] using hp'
    have hsum : z.im^2 + ‖w‖^2 = 0 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,hz,one_mul] at hzw
      nlinarith
    have hz' : z.im = 0 := by nlinarith [sq_nonneg ‖w‖]
    have hw' : ‖w‖ = 0 := by nlinarith [sq_nonneg z.im]
    have ze : z = 1 := Complex.ext hz hz'
    have we : w = 0 := norm_eq_zero.mp hw'
    apply h
    rw [hUzw,ze,we]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [embeddedSU2Block,Matrix.one_apply]

theorem su2NorthFiber_mul_closed (P U : Mat3) (hP : su3LastColumn P = su3North)
    (hU : su3LastColumn U = su3North) : su3LastColumn (P*U) = su3North := by
  rw [su3LastColumn_mul,hU,su3MulVec_north,hP]

theorem su2NorthFiber_star_closed (P : Mat3)
    (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hN : su3LastColumn P = su3North) : su3LastColumn (star P) = su3North := by
  obtain ⟨z,w,_,h⟩ := (su3LastColumn_stabilizer_exact P hP).mp hN
  rw [h]
  funext i
  fin_cases i <;>
    norm_num [su3LastColumn,su3North,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,embeddedSU2Block]

def su2TranslatedStereoOpen (P : Mat3) : Set Mat3 := (fun U => star P*U) ⁻¹' su2StereoOpen

noncomputable def su2TranslatedStereo (P : Mat3) (U : Mat3) : Space3 := su2Stereo (star P*U)

noncomputable def su2TranslatedStereoInv (P : Mat3) (x : Space3) : Mat3 := P*su2StereoInv x

theorem su2TranslatedStereoOpen_exact (P U : Mat3)
    (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hPn : su3LastColumn P = su3North) (hUn : su3LastColumn U = su3North) :
    U ∈ su2TranslatedStereoOpen P ↔ U ≠ P := by
  let Q : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨P,hP⟩
  have hs : star P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := (star Q).property
  have hp : P*star P = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hP).1
  have hq : star P*P = 1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hP).1
  change star P*U ∈ su2StereoOpen ↔ U ≠ P
  rw [su2StereoOpen_exact _ (mul_mem hs hU)
    (su2NorthFiber_mul_closed _ _ (su2NorthFiber_star_closed P hP hPn) hUn)]
  constructor
  · intro h he
    exact h (he.symm ▸ hq)
  · intro h he
    apply h
    have hh := congrArg (fun M : Mat3 => P*M) he
    simpa [← mul_assoc,hp] using hh

theorem su2TranslatedStereo_inv (P : Mat3)
    (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (x : Space3) :
    su2TranslatedStereo P (su2TranslatedStereoInv P x) = x := by
  have hp : star P*P = 1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hP).1
  simp only [su2TranslatedStereo,su2TranslatedStereoInv,← mul_assoc,hp,one_mul,su2Stereo_inv]

theorem su2TranslatedStereoInv_stereo (P U : Mat3)
    (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (hPn : su3LastColumn P = su3North) (hUn : su3LastColumn U = su3North)
    (hO : U ∈ su2TranslatedStereoOpen P) : su2TranslatedStereoInv P (su2TranslatedStereo P U) = U := by
  let Q : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨P,hP⟩
  have hs : star P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := (star Q).property
  have hp : P*star P = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hP).1
  simp only [su2TranslatedStereo,su2TranslatedStereoInv]
  rw [su2StereoInv_stereo _ (mul_mem hs hU)
    (su2NorthFiber_mul_closed _ _ (su2NorthFiber_star_closed P hP hPn) hUn) hO,
    ← mul_assoc,hp,one_mul]

end SAQG.Foundation.WessZumino

/-! ### WessZuminoSU2IntegerPeriod -/
/-! Remove the provisional omitted-pole null assumption by moving the
single chart pole to one genuine common regular matrix of the original
finite family. A fixed left translation preserves the actual Cartan
density and all original face identifications. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

theorem wzSU2Cartan_leftTranslate (P : Mat3)
    (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (U : SmoothSU3 Space3) (x : Space3) :
    wzSU2Cartan (leftTranslateSU3 P hP U) x = wzSU2Cartan U x := by
  simp only [wzSU2Cartan,cubeDensity,leftTranslate_current]

theorem wzActualSU2_closed_chain_integerPeriod
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Fmap : ι → SmoothSU3 Real4) (hNorth : ∀ i x, x ∈ wzClosedSimplex3 →
      su3LastColumn (wzOrdinaryExactField (Fmap i).field x) = su3North)
    (owner : ι × Fin 4 → κ) (V : κ → Duffy2 → Mat3)
    (hV : ∀ k, Differentiable ℝ (V k)) (c : ι → ℤ)
    (hTrace : ∀ i j, EqOn (wzGenericDuffyFace (Fmap i).field j)
      (V (owner (i,j))) (Icc (0:Duffy2) 1))
    (hCycle : ∀ k, (∑ a : ι × Fin 4, if owner a = k then c a.1*wzSimplexFaceSign a.2 else 0) = 0) :
    ∃ m : ℤ, (∑ i,(c i : ℝ)*∫ x in wzClosedSimplex3,
        wzSU2Cartan (pullbackSmoothSU3 (Fmap i) su3Barycentric3 wzBarycentric3_contDiff) x) =
      (m : ℝ)*(24*Real.pi^2) := by
  let U (i : ι) := pullbackSmoothSU3 (Fmap i) su3Barycentric3 wzBarycentric3_contDiff
  obtain ⟨y,_,hy⟩ := wzActualSU2Family_commonFiniteRegularFiber U hNorth
    (univ : Set Space3) isOpen_univ ⟨0,mem_univ 0⟩
  let P : Mat3 := su2StereoInv y
  have hP := (su2StereoInv_in_fiber y).1
  have hPN := (su2StereoInv_in_fiber y).2
  let Q : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨P,hP⟩
  have hPs : star P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := (star Q).property
  let G (i : ι) := leftTranslateSU3 (star P) hPs (Fmap i)
  let W (k : κ) (z : Duffy2) := star P * V k z
  have hW (k : κ) : Differentiable ℝ (W k) := (hV k).const_mul (star P)
  have hGN (i : ι) (x : Space3) (hx : x ∈ wzClosedSimplex3) :
      su3LastColumn (wzOrdinaryExactField (G i).field x) = su3North :=
    su2NorthFiber_mul_closed _ _ (su2NorthFiber_star_closed P hP hPN) (hNorth i x hx)
  have hGT (i : ι) (j : Fin 4) :
      EqOn (wzGenericDuffyFace (G i).field j) (W (owner (i,j))) (Icc (0:Duffy2) 1) := by
    intro z hz
    exact congrArg (fun M : Mat3 => star P*M) (hTrace i j hz)
  have hGNul (i : ι) : volume (wzClosedSimplex3 \ su2RegularChartDomain
      (pullbackSmoothSU3 (G i) su3Barycentric3 wzBarycentric3_contDiff)) = 0 := by
    refine measure_mono_null ?_ ((hy i).1.measure_zero volume)
    intro x hx
    have hi : (U i).field x ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := (U i).unitary_det x
    have hOp := su2TranslatedStereoOpen_exact P ((U i).field x) hP hi hPN (hNorth i x hx.1)
    have hn : (U i).field x ∉ su2TranslatedStereoOpen P := hx.2
    exact ⟨hx.1,not_not.mp (fun he => hn (hOp.mpr he))⟩
  obtain ⟨m,hm⟩ := wzActualSU2_closed_chain_uncut_integerPeriod_of_nullPole
    G hGN hGNul owner W hW c hGT hCycle
  have hComm (i : ι) :
      pullbackSmoothSU3 (G i) su3Barycentric3 wzBarycentric3_contDiff =
        leftTranslateSU3 (star P) hPs (U i) := by
    apply smoothSU3_eq_of_field
    rfl
  refine ⟨m,?_⟩
  simpa only [hComm,wzSU2Cartan_leftTranslate] using hm

end SAQG.Foundation.WessZumino

/-! ### WessZuminoDeformationFaces -/
/-! Preserve the actual matched prism-face witnesses in the checked
finite-cycle omitted-point deformation, so the embedded target is
itself an input to the finite signed degree comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem wzLocalFiniteSmoothCycle_ordinary_deformation_with_faces
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : ι → LocalWZSimplex3) (c : ι → ℤ) (f : ι × Fin 4 → κ)
    (hTrace : ∀ a b : ι × Fin 4, f a = f b → ∀ z ∈ Icc (0 : Duffy2) 1,
      (F a.1).field (Fin.insertNth a.2 0 (wzDuffy2 z)) =
        (F b.1).field (Fin.insertNth b.2 0 (wzDuffy2 z)))
    (hCycle : ∀ k, (∑ a : ι × Fin 4,
      if f a = k then c a.1*wzSimplexFaceSign a.2 else 0) = 0) :
    ∃ P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ,
      ∃ (U : ι → SmoothSU3 WZBarycentricChart) (V : κ → SmoothSU3 WZFaceChart),
        (∀ i x, x ∈ su3Simplex3Weights →
          (U i).field (0,x) = (F i).field x ∧
          ∃ z w : ℂ, ‖z‖^2+‖w‖^2 = 1 ∧
            (U i).field (1,x) = (P * su3PoleSection (-su3North)) * embeddedSU2Block z w) ∧
        (∀ i j, EqOn (wzDuffySimplexFace (U i) j).field (V (f (i,j))).field wzFacePrism) ∧
        wzOrdinaryChainIntegral c U 0 = wzOrdinaryChainIntegral c U 1 := by
  classical
  obtain ⟨P,hP,U,hPole,hRep⟩ := wzLocalSimplexFamily_common_global_representatives F
  let V (k : κ) : SmoothSU3 WZFaceChart :=
    if h : ∃ a, f a = k then wzDuffySimplexFace (U h.choose.1) h.choose.2 else wzIdentityFace
  have hFace i j : EqOn (wzDuffySimplexFace (U i) j).field (V (f (i,j))).field wzFacePrism := by
    intro p hp
    let z := p.2
    have hz : z ∈ Icc (0 : Duffy2) 1 := hp.2
    let k := f (i,j)
    have hOwn : ∃ a, f a = k := ⟨(i,j),rfl⟩
    let a := hOwn.choose
    have hfa : f a = k := hOwn.choose_spec
    have hV : V k = wzDuffySimplexFace (U a.1) a.2 := dite_eq_left hOwn
    change (wzDuffySimplexFace (U i) j).field p = (V k).field p
    rw [hV]
    change (U i).field (p.1,Fin.insertNth j 0 (wzDuffy2 z)) =
      (U a.1).field (p.1,Fin.insertNth a.2 0 (wzDuffy2 z))
    rw [hRep i (show (p.1,Fin.insertNth j 0 (wzDuffy2 z)) ∈
        (univ : Set ℝ) ×ˢ su3Simplex3Weights from ⟨mem_univ _,wzDuffySimplexFace_mem j z hz⟩),
      hRep a.1 (show (p.1,Fin.insertNth a.2 0 (wzDuffy2 z)) ∈
        (univ : Set ℝ) ×ˢ su3Simplex3Weights from ⟨mem_univ _,wzDuffySimplexFace_mem a.2 z hz⟩)]
    exact congrArg (su3TranslatedPoleDeform P p.1) (hTrace (i,j) a hfa.symm z hz)
  have hh := wzDuffyChain_integral_constant c U f V hFace hCycle 0 1
  refine ⟨P,hP,U,V,?_,hFace,?_⟩
  · intro i x hx
    obtain ⟨_,hStart,hEnd⟩ := su3TranslatedPoleDeform_retract P ((F i).field x) hP
      ((F i).specialUnitary x ((F i).containsSimplex hx)) (hPole i x hx)
    constructor
    · rw [hRep i (show (0,x) ∈ (univ : Set ℝ) ×ˢ su3Simplex3Weights from ⟨mem_univ _,hx⟩)]
      exact hStart
    · obtain ⟨z,w,hzw,he⟩ := hEnd
      refine ⟨z,w,hzw,?_⟩
      rw [hRep i (show (1,x) ∈ (univ : Set ℝ) ×ˢ su3Simplex3Weights from ⟨mem_univ _,hx⟩)]
      exact he

  · simpa only [wzOrdinaryChainIntegral_eq] using hh

end SAQG.Foundation.WessZumino

/-! ### WessZuminoSU3IntegerPeriod -/
/-! Integer period of the true SU(3) Cartan form on the ordinary positively
oriented affine integration of a finite smooth simplex cycle. The local
deformation preserves the honest face witnesses, not just numbers. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set Filter MeasureTheory Function
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

theorem wzBarycentric3_closed_weights (x : Space3) (hx : x ∈ wzClosedSimplex3) :
    su3Barycentric3 x ∈ su3Simplex3Weights := by
  unfold su3Simplex3Weights
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp only [mem_inter_iff,mem_iInter,mem_setOf_eq]
  constructor
  · intro i
    fin_cases i
    · exact hx.1 0
    · exact hx.1 1
    · exact hx.1 2
    · change 0 ≤ 1-(x 0+x 1+x 2)
      exact sub_nonneg.mpr hx.2
  · rw [Fin.sum_univ_four]
    change x 0+x 1+x 2+(1-(x 0+x 1+x 2)) = 1
    ring

noncomputable def wzConstantTime {E : Type} (r : ℝ) (x : E) : ℝ × E := (r,x)

theorem wzConstantTime_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) : ContDiff ℝ 2 (wzConstantTime (E := E) r) := contDiff_const.prodMk contDiff_id

noncomputable def wzBarycentricSlice (U : SmoothSU3 WZBarycentricChart) (r : ℝ) : SmoothSU3 Real4 :=
  pullbackSmoothSU3 U (wzConstantTime r) (wzConstantTime_smooth r)

noncomputable def wzAffineSlice (U : SmoothSU3 WZBarycentricChart) (r : ℝ) : SmoothSU3 Space3 :=
  pullbackSmoothSU3 (wzBarycentricSlice U r) su3Barycentric3 wzBarycentric3_contDiff

theorem wzAffineSlice_cubeDensity (U : SmoothSU3 WZBarycentricChart) (r : ℝ) (x : Space3) :
    cubeDensity (wzAffineSlice U r) (spaceBasis 0) (spaceBasis 1) (spaceBasis 2) x =
      chartCube (wzOrdinarySimplexChart U) (r,x) := by
  have hEq : wzAffineSlice U r = pullbackSmoothSU3 (wzOrdinarySimplexChart U)
      (wzConstantTime r) (wzConstantTime_smooth r) := by
    apply smoothSU3_eq_of_field
    rfl
  have hDeriv : HasFDerivAt (wzConstantTime r)
      ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) x :=
    (hasFDerivAt_const r x).prodMk (hasFDerivAt_id x)
  simp only [hEq,cubeDensity,chartCube,pullbackSmoothSU3_current,hDeriv.fderiv] <;> rfl

theorem wzOrdinarySimplexIntegral_re (U : SmoothSU3 WZBarycentricChart) (r : ℝ) :
    (wzOrdinarySimplexIntegral U r).re = ∫ x in wzClosedSimplex3,wzSU2Cartan (wzAffineSlice U r) x := by
  have hi : IntegrableOn (fun x => chartCube (wzOrdinarySimplexChart U) (r,x)) wzClosedSimplex3 :=
    (((chartCube_contDiff (wzOrdinarySimplexChart U)).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact wzClosedSimplex3_isCompact)
  change Complex.reCLM (∫ x in wzClosedSimplex3,chartCube (wzOrdinarySimplexChart U) (r,x)) = _
  rw [← Complex.reCLM.integral_comp_comm hi]
  simp only [wzSU2Cartan,wzAffineSlice_cubeDensity] <;> rfl

theorem wzOrdinaryChainIntegral_re {ι : Type*} [Fintype ι]
    (U : ι → SmoothSU3 WZBarycentricChart) (c : ι → ℤ) (r : ℝ) :
    (wzOrdinaryChainIntegral c U r).re =
      ∑ i,(c i : ℝ)*∫ x in wzClosedSimplex3,wzSU2Cartan (wzAffineSlice (U i) r) x := by
  simp [wzOrdinaryChainIntegral,Complex.re_sum,Complex.mul_re,wzOrdinarySimplexIntegral_re]

noncomputable def wzLocalSU3Cartan (F : LocalWZSimplex3) (x : Space3) : ℝ :=
  let f := F.field ∘ su3Barycentric3
  let ℓ (i : Fin 3) : Mat3 := star (f x)*(fderiv ℝ f x (spaceBasis i))
  (traceWedgeCube (ℓ 0) (ℓ 1) (ℓ 2)).re

theorem wzOriginalLocalSU3Cartan_eq_affine_integral
    (F : LocalWZSimplex3) (U : SmoothSU3 WZBarycentricChart)
    (hF : ∀ y ∈ su3Simplex3Weights, U.field (0,y) = F.field y) :
    (∫ x in wzClosedSimplex3,wzLocalSU3Cartan F x) =
      ∫ x in wzClosedSimplex3,wzSU2Cartan (wzAffineSlice U 0) x := by
  apply setIntegral_congr_ae wzClosedSimplex3_isCompact.isClosed.measurableSet
  filter_upwards [wzOpenSimplex3_ae_eq_closed] with x hAE hx
  have ho := hAE.mpr hx
  have h : (wzAffineSlice U 0).field =ᶠ[𝓝 x] F.field ∘ su3Barycentric3 := by
    apply Filter.eventually_of_mem (wzOpenSimplex3_isOpen.mem_nhds ho)
    intro y hy
    exact hF (su3Barycentric3 y) (wzBarycentric3_closed_weights y ⟨fun i => (hy.1 i).le,hy.2.le⟩)
  simp only [wzLocalSU3Cartan,wzSU2Cartan,cubeDensity,current,invField,dM,h.self_of_nhds,h.fderiv_eq]

theorem wzActualSU3_closed_chain_integerPeriod
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : ι → LocalWZSimplex3) (c : ι → ℤ) (owner : ι × Fin 4 → κ)
    (hTrace : ∀ a b : ι × Fin 4, owner a = owner b → ∀ z ∈ Icc (0:Duffy2) 1,
      (F a.1).field (Fin.insertNth a.2 0 (wzDuffy2 z)) =
        (F b.1).field (Fin.insertNth b.2 0 (wzDuffy2 z)))
    (hCycle : ∀ k, (∑ a : ι × Fin 4, if owner a = k then c a.1*wzSimplexFaceSign a.2 else 0) = 0) :
    ∃ m : ℤ, (∑ i,(c i : ℝ)*∫ x in wzClosedSimplex3,wzLocalSU3Cartan (F i) x) =
      (m : ℝ)*(24*Real.pi^2) := by
  obtain ⟨P,hP,U,V,hEnd,hSeam,hInt⟩ :=
    wzLocalFiniteSmoothCycle_ordinary_deformation_with_faces F c owner hTrace hCycle
  let Q : Mat3 := P * su3PoleSection (-su3North)
  have hs : su3PoleSection (-su3North) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
    rw [← su3StereoInv_zero]
    exact su3PoleSection_specialUnitary _ (su3StereoInv_unit _) (su3StereoInv_mem_pole _)
  have hQ : Q ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := mul_mem hP hs
  let q : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨Q,hQ⟩
  have hQs : star Q ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := (star q).property
  have hOne : star Q*Q = 1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hQ).1
  let G (i : ι) := leftTranslateSU3 (star Q) hQs (wzBarycentricSlice (U i) 1)
  let W (k : κ) (z : Duffy2) : Mat3 := star Q*(V k).field (1,z)
  have hN (i : ι) (x : Space3) (hx : x ∈ wzClosedSimplex3) :
      su3LastColumn (wzOrdinaryExactField (G i).field x) = su3North := by
    obtain ⟨z,w,_,he⟩ := (hEnd i _ (wzBarycentric3_closed_weights x hx)).2
    change su3LastColumn (star Q*(U i).field (1,su3Barycentric3 x)) = _
    change (U i).field (1,su3Barycentric3 x) = Q*embeddedSU2Block z w at he
    rw [he,← mul_assoc,hOne,one_mul]
    exact embeddedSU2_lastColumn _ _
  have hW (k : κ) : Differentiable ℝ (W k) :=
    (((V k).smooth.differentiable (by decide)).comp
      ((wzConstantTime_smooth (E := Duffy2) 1).differentiable (by decide))).const_mul (star Q)
  have hT (i : ι) (j : Fin 4) :
      EqOn (wzGenericDuffyFace (G i).field j) (W (owner (i,j))) (Icc (0:Duffy2) 1) := by
    intro z hz
    exact congrArg (fun M : Mat3 => star Q*M) (hSeam i j
      (show (1,z) ∈ wzFacePrism from ⟨mem_univ _,hz⟩))
  obtain ⟨m,hm⟩ := wzActualSU2_closed_chain_integerPeriod G hN owner W hW c hT hCycle
  have hComm (i : ι) :
      pullbackSmoothSU3 (G i) su3Barycentric3 wzBarycentric3_contDiff =
        leftTranslateSU3 (star Q) hQs (wzAffineSlice (U i) 1) := by
    apply smoothSU3_eq_of_field
    rfl
  have hR := congrArg Complex.re hInt
  simp only [wzOrdinaryChainIntegral_re] at hR
  refine ⟨m,?_⟩
  calc
    _ = ∑ i,(c i : ℝ)*∫ x in wzClosedSimplex3,wzSU2Cartan (wzAffineSlice (U i) 0) x := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun a : ℝ => (c i : ℝ)*a)
        (wzOriginalLocalSU3Cartan_eq_affine_integral (F i) (U i) (fun y hy => (hEnd i y hy).1))
    _ = _ := hR.trans (by simpa only [hComm,wzSU2Cartan_leftTranslate] using hm)

end SAQG.Foundation.WessZumino

#print axioms SAQG.Foundation.WessZumino.wzActualSU2_closed_chain_compact_test_comparison
#print axioms SAQG.Foundation.WessZumino.wzActualSU3_closed_chain_integerPeriod
