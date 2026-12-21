import Gravity.MaterialActualTameMetricCoefficients
import Gravity.MaterialActualTameCompactEstimate

/-! Genuine finite C^k estimate for the original metric stage,
including cutoff multiplication and fixed compact-support preservation.
No assertion of a Nash--Moser submersion is made here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open MaterialLinearExpression

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_actual_cutoff_metric_test_support
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (C h : H→MaterialSmallMatrix)
    (ell : Tangent→L[ℝ]ℝ) (χ : H→ℝ) :
    tsupport (fun x=>χ x*ell (actualMaterialLocalMetricTest κ F U Ui d N C h x))⊆tsupport h := by
  intro q hq
  by_contra bad
  have neg : q∉tsupport (actualMaterialLocalMetricTest κ F U Ui d N C h) :=
    fun hz=>bad (original_actual_material_local_metric_test_support κ F U Ui d N C h hz)
  have E := notMem_tsupport_iff_eventuallyEq.mp neg
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hq
  filter_upwards [E] with x ex
  change actualMaterialLocalMetricTest κ F U Ui d N C h x=0 at ex
  change χ x*ell (actualMaterialLocalMetricTest κ F U Ui d N C h x)=0
  rw [ex,map_zero,mul_zero]

theorem original_actual_computed_metric_cutoff_finite_Ck
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (ell : Tangent→L[ℝ]ℝ) (χ : H→ℝ)
    {O K : Set H} (hO : IsOpen O) (hK : IsCompact K) (sub : K⊆O)
    (aF : ∀ q∈O,AnalyticFieldAt F U Ui q)
    (aN : ∀ q∈O,∀ i,AnalyticTangent (fun x=>N x i) q)
    (gRank : ∀ q∈O,(actualMaterialGramArray κ F U Ui d q).det≠0)
    (nRank : ∀ q∈O,(actualMaterialNineNormalMatrix κ F U Ui q d (N q)).det≠0)
    (hχ : ContDiffOn ℝ ∞ χ O) (k : ℕ) :
    let C := fun x=>actualMaterialMissingArray κ F U Ui x d (N x)
    (∀ q∈O,(C q).det≠0) →
    (∀ q∈O,actualMetricCurlDenominator d C (actualMaterialRaisedSymbols κ F U Ui d) q≠0) →
    ∃ L≥0,∀ h : H→MaterialSmallMatrix,
      (∀ i j,ContDiffOn ℝ ∞ (fun x=>h x i j) O) →
      ∀ B≥0,(∀ x∈K,∀ i j n,n≤k+2 →
        ‖iteratedFDeriv ℝ n (fun y=>h y i j) x‖≤B) →
      let Y := fun x=>χ x*ell (actualMaterialLocalMetricTest κ F U Ui d N C h x)
      (∀ x∈K,∀ j≤k,‖iteratedFDeriv ℝ j Y x‖≤L*B) ∧ tsupport Y⊆tsupport h := by
  intro C cRank curl
  let E := actualMetricScalarLiftExpression κ F U Ui d N C ell
  have ed := original_computed_metric_expression_coefficients κ F U Ui d N ell O
    aF aN gRank nRank cRank curl
  have eS : SmoothCoefficients O E := actualMetricExpression_coefficients_smooth κ F U Ui d N C ell O ed
  have er : order E≤2 := original_actual_metric_lift_expression_order κ F U Ui d N C ell
  obtain ⟨L,L0,Q⟩ := cutoff_finite_compact_Ck_bound E χ hO hK sub eS hχ k
  refine ⟨L,L0,?_⟩
  intro h hh B B0 bounds Y
  have heq : EqOn (fun x=>χ x*eval (actualMetricJetSlots h) E x) Y O := by
    intro x hx
    have germ : ∀ᶠ y in 𝓝 x,(actualMaterialGramArray κ F U Ui d y).det≠0 :=
      (show ∀ᶠ y in 𝓝 x,y∈O from hO.mem_nhds hx).mono (fun y hy=>gRank y hy)
    exact congrArg (fun a : ℝ=>χ x*a)
      (original_actual_metric_lift_expression_exact κ F U Ui d N C h ell x germ)
  have hb : ∀ q∈K,∀ i n,n≤k+order E → ‖iteratedFDeriv ℝ n (actualMetricJetSlots h i) q‖≤B :=
    fun q hq i n hn=>bounds q hq i.1 i.2 n (hn.trans (Nat.add_le_add_left er k))
  refine ⟨?_,original_actual_cutoff_metric_test_support κ F U Ui d N C h ell χ⟩
  intro x hx j hj
  have ex := sub hx
  have FDerivEq :
      iteratedFDeriv ℝ j (fun y=>χ y*eval (actualMetricJetSlots h) E y) x=iteratedFDeriv ℝ j Y x :=
    (iteratedFDerivWithin_of_isOpen j hO ex).symm.trans
      ((iteratedFDerivWithin_congr heq ex j).trans (iteratedFDerivWithin_of_isOpen j hO ex))
  rw [←FDerivEq]
  exact Q (actualMetricJetSlots h) (fun i=>hh i.1 i.2) B B0 hb x hx j hj

#print axioms original_actual_cutoff_metric_test_support
#print axioms original_actual_computed_metric_cutoff_finite_Ck
end SAQG.Sections.Gravity.MaterialGramConnection
