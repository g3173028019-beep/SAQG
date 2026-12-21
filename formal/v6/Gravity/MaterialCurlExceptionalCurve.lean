import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! SAQG original §9, ll.2793–2807. The actual affine two-control response
need not hit zero for any angle. If it does, its parameter is on the
smooth Cramer curve, which has zero planar measure. The theorem derives
the positive uniform curl margin for the whole circle, including
arbitrarily small controls, with no vacuum occupation statement. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
open Set Filter Matrix MeasureTheory
open scoped Matrix Topology ContDiff ENNReal NNReal MeasureTheory
namespace SAQG.Sections.Gravity.MaterialCurl

abbrev RingControls := Fin 2→ℝ
abbrev SpatialCurl := Fin 3→ℝ
abbrev CurlResponse := Matrix (Fin 3) (Fin 2) ℝ
def angularRing : Set ℝ := Icc 0 (2*Real.pi)

theorem curl_response_gram_det_ne_zero (G : CurlResponse)
    (h : Function.Injective G.mulVec) : (Gᵀ*G).det≠0 := by
  have K : LinearMap.ker G.mulVecLin=⊥ := LinearMap.ker_eq_bot.mpr h
  have KG : LinearMap.ker (Gᵀ*G).mulVecLin=⊥ :=
    (ker_mulVecLin_transpose_mul_self G).trans K
  have hInj : Function.Injective (Gᵀ*G).mulVec := LinearMap.ker_eq_bot.mp KG
  have hU := Matrix.mulVec_injective_iff_isUnit.mp hInj
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)

/-- The literal normal-equation inverse in the long manuscript. -/
def curlExceptionalParameter (f : ℝ→SpatialCurl) (G : ℝ→CurlResponse)
    (y : ℝ) : RingControls :=
  -(((G y)ᵀ*G y)⁻¹ *ᵥ ((G y)ᵀ *ᵥ f y))

theorem original_bad_angular_control_lies_on_curve
    (f : ℝ→SpatialCurl) (G : ℝ→CurlResponse) (y : ℝ)
    (hG : Function.Injective (G y).mulVec) (τ : RingControls) (bad : f y+G y *ᵥ τ=0) :
    τ=curlExceptionalParameter f G y := by
  let B := (G y)ᵀ*G y
  have DB : IsUnit B.det := isUnit_iff_ne_zero.mpr (curl_response_gram_det_ne_zero (G y) hG)
  have E : G y *ᵥ τ=-(f y) := eq_neg_of_add_eq_zero_right bad
  unfold curlExceptionalParameter
  change τ=-(B⁻¹ *ᵥ ((G y)ᵀ *ᵥ f y))
  calc
    τ = (B⁻¹*B) *ᵥ τ := by rw [nonsing_inv_mul _ DB,one_mulVec]
    _ = B⁻¹ *ᵥ ((G y)ᵀ *ᵥ (G y *ᵥ τ)) := by simp only [B,mulVec_mulVec]
    _ = -(B⁻¹ *ᵥ ((G y)ᵀ *ᵥ f y)) := by rw [E,mulVec_neg,mulVec_neg]

private theorem ring_nonempty : angularRing.Nonempty :=
  ⟨0,⟨le_rfl,by positivity⟩⟩

private theorem weighted_gram_component_C1 (G : ℝ→CurlResponse)
    (Gh : ∀ i a,ContDiffOn ℝ 1 (fun y=>G y i a) angularRing) (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun y=>((G y)ᵀ*G y) i j) angularRing := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three]
  exact (((Gh 0 i).mul (Gh 0 j)).add ((Gh 1 i).mul (Gh 1 j))).add ((Gh 2 i).mul (Gh 2 j))

private theorem curve_transposed_source_C1 (f : ℝ→SpatialCurl) (G : ℝ→CurlResponse)
    (fh : ∀ i,ContDiffOn ℝ 1 (fun y=>f y i) angularRing)
    (Gh : ∀ i a,ContDiffOn ℝ 1 (fun y=>G y i a) angularRing) (i : Fin 2) :
    ContDiffOn ℝ 1 (fun y=>((G y)ᵀ *ᵥ f y) i) angularRing := by
  simp only [Matrix.mulVec,Matrix.transpose_apply,dotProduct,Fin.sum_univ_three]
  exact (((Gh 0 i).mul (fh 0)).add ((Gh 1 i).mul (fh 1))).add ((Gh 2 i).mul (fh 2))

theorem actual_curl_exceptional_curve_C1 (f : ℝ→SpatialCurl) (G : ℝ→CurlResponse)
    (fh : ∀ i,ContDiffOn ℝ 1 (fun y=>f y i) angularRing)
    (Gh : ∀ i a,ContDiffOn ℝ 1 (fun y=>G y i a) angularRing)
    (hG : ∀ y∈angularRing, Function.Injective (G y).mulVec) :
    ContDiffOn ℝ 1 (curlExceptionalParameter f G) angularRing := by
  let B := fun y=>(G y)ᵀ*G y
  let g := fun y=>(G y)ᵀ *ᵥ f y
  have C := weighted_gram_component_C1 G Gh
  have T := curve_transposed_source_C1 f G fh Gh
  have hD : ContDiffOn ℝ 1 (fun y=>(B y).det) angularRing := by
    simp only [Matrix.det_fin_two,B]
    exact ((C 0 0).mul (C 1 1)).sub ((C 0 1).mul (C 1 0))
  have hI : ContDiffOn ℝ 1 (fun y=>(B y).det⁻¹) angularRing :=
    hD.inv (fun y hy=>curl_response_gram_det_ne_zero (G y) (hG y hy))
  apply contDiffOn_pi.mpr
  intro i
  have invEntry (a b : Fin 2) :
      ContDiffOn ℝ 1 (fun y=>(B y)⁻¹ a b) angularRing := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    apply hI.mul
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.adjugate_fin_two,Matrix.of_apply,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.empty_val',Matrix.head_cons,Matrix.tail_cons,
        Fin.isValue] <;>
      first | exact C 1 1 | exact (C 0 1).neg | exact (C 1 0).neg | exact C 0 0
  change ContDiffOn ℝ 1 (fun y=>-(((B y)⁻¹) *ᵥ (g y)) i) angularRing
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  exact (((invEntry i 0).mul (T 0)).add ((invEntry i 1).mul (T 1))).neg

def angularCurlBad (f : ℝ→SpatialCurl) (G : ℝ→CurlResponse) : Set RingControls :=
  {τ | ∃ y∈angularRing,f y+G y *ᵥ τ=0}

theorem original_angular_bad_controls_have_zero_area
    (f : ℝ→SpatialCurl) (G : ℝ→CurlResponse)
    (fh : ∀ i,ContDiffOn ℝ 1 (fun y=>f y i) angularRing)
    (Gh : ∀ i a,ContDiffOn ℝ 1 (fun y=>G y i a) angularRing)
    (hG : ∀ y∈angularRing,Function.Injective (G y).mulVec) :
    volume (angularCurlBad f G)=0 := by
  have hS := actual_curl_exceptional_curve_C1 f G fh Gh hG
  obtain ⟨K,hK⟩ := hS.exists_lipschitzOnWith (by simp) (convex_Icc _ _) isCompact_Icc
  have hDim : dimH (curlExceptionalParameter f G '' angularRing)<(2:ℝ≥0) := by
    refine lt_of_le_of_lt ((hK.dimH_image_le).trans ?_) (show (1:ℝ≥0∞)<(2:ℝ≥0) by norm_num)
    simpa only [Real.dimH_univ] using dimH_mono (subset_univ angularRing)
  have ν : (μH[(2:ℝ≥0)] : Measure RingControls)=volume := by
    convert (hausdorffMeasure_pi_real (ι:=Fin 2)) using 1; norm_num
  have hZero : volume (curlExceptionalParameter f G '' angularRing)=0 := by
    rw [←ν]
    exact hausdorffMeasure_of_dimH_lt hDim
  refine measure_mono_null ?_ hZero
  rintro τ ⟨y,hy,h⟩
  exact ⟨y,hy,(original_bad_angular_control_lies_on_curve f G y (hG y hy) τ h).symm⟩

def totalSquaredCurl (f : ℝ→SpatialCurl) (G : ℝ→CurlResponse) (τ : RingControls) (y : ℝ) : ℝ :=
  ∑ i,(f y i+(G y *ᵥ τ) i)^2

theorem original_actual_circle_strict_curl_margin
    (f : ℝ→SpatialCurl) (G : ℝ→CurlResponse) (τ : RingControls)
    (fh : ∀ i,ContinuousOn (fun y=>f y i) angularRing)
    (Gh : ∀ i a,ContinuousOn (fun y=>G y i a) angularRing)
    (good : τ∉angularCurlBad f G) :
    ∃ m>0,∀ y∈angularRing, m≤totalSquaredCurl f G τ y := by
  have S (i : Fin 3) : ContinuousOn (fun y=>(f y i+(G y *ᵥ τ) i)^2) angularRing := by
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    exact ((fh i).add (((Gh i 0).mul continuousOn_const).add ((Gh i 1).mul continuousOn_const))).pow 2
  have T : ContinuousOn (totalSquaredCurl f G τ) angularRing := by
    change ContinuousOn (fun y=>∑ i,(f y i+(G y *ᵥ τ) i)^2) angularRing
    simp only [Fin.sum_univ_three]
    exact ((S 0).add (S 1)).add (S 2)
  obtain ⟨y,hy,hMin⟩ := isCompact_Icc.exists_isMinOn ring_nonempty T
  have hP : 0<totalSquaredCurl f G τ y := by
    by_contra! N
    have M (i : Fin 3) : (f y i+(G y *ᵥ τ) i)^2≤totalSquaredCurl f G τ y :=
      Finset.single_le_sum (f:=fun i=>(f y i+(G y *ᵥ τ) i)^2) (fun i _=>sq_nonneg _)
        (Finset.mem_univ i)
    apply good
    refine ⟨y,hy,funext fun i=>?_⟩
    have eq := le_antisymm ((M i).trans N) (sq_nonneg _)
    exact (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp eq
  exact ⟨_,hP,hMin⟩

theorem original_arbitrarily_small_regular_angular_controls
    (f : ℝ→SpatialCurl) (G : ℝ→CurlResponse)
    (fh : ∀ i,ContDiffOn ℝ 1 (fun y=>f y i) angularRing)
    (Gh : ∀ i a,ContDiffOn ℝ 1 (fun y=>G y i a) angularRing)
    (hG : ∀ y∈angularRing, Function.Injective (G y).mulVec) (r : ℝ) (hr : 0<r) :
    ∃ τ : RingControls, ‖τ‖<r ∧ ∃ m>0,∀ y∈angularRing,m≤totalSquaredCurl f G τ y := by
  have N := original_angular_bad_controls_have_zero_area f G fh Gh hG
  have E : ¬Metric.ball (0:RingControls) r⊆angularCurlBad f G := by
    intro incl
    exact (Metric.measure_ball_pos volume (0:RingControls) hr).ne'
      (measure_mono_null incl N)
  obtain ⟨τ,hτ,hg⟩ := Set.not_subset.mp E
  exact ⟨τ,by simpa only [Metric.mem_ball,dist_zero_right] using hτ,
    original_actual_circle_strict_curl_margin f G τ (fun i=>(fh i).continuousOn)
      (fun i a=>(Gh i a).continuousOn) hg⟩

theorem original_angular_curl_regular_almost_sure
    (f : ℝ→SpatialCurl) (G : ℝ→CurlResponse)
    (fh : ∀ i,ContDiffOn ℝ 1 (fun y=>f y i) angularRing)
    (Gh : ∀ i a,ContDiffOn ℝ 1 (fun y=>G y i a) angularRing)
    (hG : ∀ y∈angularRing, Function.Injective (G y).mulVec)
    (μ : Measure RingControls) (hμ : μ ≪ volume) :
    ∀ᵐ τ ∂μ,∃ m>0,∀ y∈angularRing,m≤totalSquaredCurl f G τ y := by
  have h0 : μ (angularCurlBad f G)=0 := hμ (original_angular_bad_controls_have_zero_area f G fh Gh hG)
  have hg : ∀ᵐ τ ∂μ,τ∉angularCurlBad f G := ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using h0)
  exact hg.mono (fun τ hτ=>original_actual_circle_strict_curl_margin f G τ
    (fun i=>(fh i).continuousOn) (fun i a=>(Gh i a).continuousOn) hτ)

#print axioms curl_response_gram_det_ne_zero
#print axioms original_bad_angular_control_lies_on_curve
#print axioms actual_curl_exceptional_curve_C1
#print axioms original_angular_bad_controls_have_zero_area
#print axioms original_actual_circle_strict_curl_margin
#print axioms original_arbitrarily_small_regular_angular_controls
#print axioms original_angular_curl_regular_almost_sure
end SAQG.Sections.Gravity.MaterialCurl
