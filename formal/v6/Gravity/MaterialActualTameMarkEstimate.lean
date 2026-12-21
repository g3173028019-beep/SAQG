import Gravity.MaterialActualTameMarkReadout

/-! Source-exact finite C^k mark residual estimate, along the same
native registered angular direction of the actual decoded metric
solution. The genuine coefficient hypotheses stay visible. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets MaterialLinearExpression

theorem original_actual_native_mark_metric_readout_support
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C h : MovingInput→MaterialSmallMatrix)
    (z : MovingInput→MovingInput×MovingInput) (dy : MovingInput) (χ : MovingInput→ℝ) :
    tsupport (fun q=>χ q * actualNativeDirectionalMarkVariation p z
      (actualDecodedMaterialMetricTest p d N C h) dy q)⊆tsupport h := by
  let V := actualDecodedMaterialMetricTest p d N C h
  let Y := actualMaterialLocalMetricTest p.κ (movingLaboratory p) (movingU p) (movingInv p) d N C h
  intro q hq
  by_contra hbad
  have zeroAt (x : MovingInput) (hx : x∉tsupport h) :
      χ x * actualNativeDirectionalMarkVariation p z V dy x = 0 := by
    have r : x∉tsupport Y := fun hy=>hx
      (original_actual_material_local_metric_test_support p.κ (movingLaboratory p)
        (movingU p) (movingInv p) d N C h hy)
    have vz : V=ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp r] with y e
      change Y y=0 at e
      change decodedOffsetLift p y (Y y)=0
      rw [e]
      have r0 : tangentReadings (0:Tangent)=0 := tangentReadingLinear.map_zero
      simp [decodedOffsetLift,r0]
    have ev : V x=0 := vz.eq_of_nhds
    have dv (i : Fin 13) : scalarPartial (fun y=>V y i) dy x=0 := by
      have c : (fun y=>V y i)=ᶠ[𝓝 x] (fun _=>0) := vz.mono fun y hy=>congrFun hy i
      unfold scalarPartial
      rw [c.fderiv_eq]
      simp
    have d0 : (fun i=>scalarPartial (fun y=>V y i) dy x) = 0 := funext dv
    have k0 : offsetDirection 0=0 := rfl
    rw [actualNativeDirectionalMarkVariation,ev,d0,k0,map_zero,map_zero,add_zero,mul_zero]
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hq
  have N0 : ∀ᶠ x in 𝓝 q,x∉tsupport h := (isClosed_tsupport h).isOpen_compl.mem_nhds hbad
  exact N0.mono (fun x hx=>zeroAt x hx)

theorem original_actual_computed_native_mark_cutoff_finite_Ck
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (z : MovingInput→MovingInput×MovingInput)
    (dy : MovingInput) (χ : MovingInput→ℝ) {O K : Set MovingInput}
    (hO : IsOpen O) (hK : IsCompact K) (sub : K⊆O)
    (aF : ∀ q∈O,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (aN : ∀ q∈O,∀ i,AnalyticTangent (fun x=>N x i) q)
    (gRank : ∀ q∈O,(actualMaterialGramArray p.κ (movingLaboratory p) (movingU p) (movingInv p) d q).det≠0)
    (nRank : ∀ q∈O,(actualMaterialNineNormalMatrix p.κ (movingLaboratory p) (movingU p) (movingInv p)
      q d (N q)).det≠0) (dRank : ∀ q∈O,(offsetDecodedMatrix p q).det≠0)
    (hz : ∀ q∈O,AnalyticAt ℝ z q)
    (hm : ∀ q∈O,AnalyticAt ℝ (movingActualMark p) (z q))
    (hχ : ContDiffOn ℝ ∞ χ O) (k : ℕ) :
    let C := fun x=>actualMaterialMissingArray p.κ (movingLaboratory p) (movingU p) (movingInv p) x d (N x)
    (∀ q∈O,(C q).det≠0) →
    (∀ q∈O,actualMetricCurlDenominator d C
      (actualMaterialRaisedSymbols p.κ (movingLaboratory p) (movingU p) (movingInv p) d) q≠0) →
    ∃ L≥0,∀ h : MovingInput→MaterialSmallMatrix,
      (∀ i j,ContDiffOn ℝ ∞ (fun x=>h x i j) O) →
      ∀ B≥0,(∀ x∈K,∀ i j n,n≤k+3 → ‖iteratedFDeriv ℝ n (fun y=>h y i j) x‖≤B) →
      let Y := fun x=>χ x*actualNativeDirectionalMarkVariation p z
        (actualDecodedMaterialMetricTest p d N C h) dy x
      (∀ x∈K,∀ j≤k,‖iteratedFDeriv ℝ j Y x‖≤L*B) ∧ tsupport Y⊆tsupport h := by
  intro C cRank curl
  let E := actualTameMarkReadoutExpression p d N C z dy
  have ec (j : Fin 13) := original_computed_metric_expression_coefficients p.κ
    (movingLaboratory p) (movingU p) (movingInv p) d N (actualTameNativeReading j) O
    aF aN gRank nRank cRank curl
  have eD (j : Fin 13) : SmoothCoefficients O (actualTameDecodedMetricExpression p d N C j) :=
    original_actual_tame_decoded_metric_coefficients p d N C j O aF dRank (fun j=>
      actualMetricExpression_coefficients_smooth p.κ (movingLaboratory p)
        (movingU p) (movingInv p) d N C (actualTameNativeReading j) O (ec j))
  have eS : SmoothCoefficients O E :=
    original_actual_tame_mark_readout_coefficients p d N C z dy O eD hz hm
  have er : order E≤3 := original_actual_tame_mark_readout_expression_order p d N C z dy
  obtain ⟨L,L0,Q⟩ := cutoff_finite_compact_Ck_bound E χ hO hK sub eS hχ k
  refine ⟨L,L0,?_⟩
  intro h hh B B0 bounds Y
  have heq : EqOn (fun x=>χ x*eval (actualMetricJetSlots h) E x) Y O := fun x hx=>
    congrArg (fun a : ℝ=>χ x*a) (original_actual_tame_mark_readout_expression_exact
      p d N C h z dy hO gRank hx)
  have hb : ∀ q∈K,∀ i n,n≤k+order E → ‖iteratedFDeriv ℝ n (actualMetricJetSlots h i) q‖≤B :=
    fun q hq i n hn=>bounds q hq i.1 i.2 n (hn.trans (Nat.add_le_add_left er k))
  refine ⟨?_,original_actual_native_mark_metric_readout_support p d N C h z dy χ⟩
  intro x hx j hj
  have ex := sub hx
  have FDerivEq :
      iteratedFDeriv ℝ j (fun y=>χ y*eval (actualMetricJetSlots h) E y) x=iteratedFDeriv ℝ j Y x :=
    (iteratedFDerivWithin_of_isOpen j hO ex).symm.trans
      ((iteratedFDerivWithin_congr heq ex j).trans (iteratedFDerivWithin_of_isOpen j hO ex))
  rw [←FDerivEq]
  exact Q (actualMetricJetSlots h) (fun i=>hh i.1 i.2) B B0 hb x hx j hj

#print axioms original_actual_native_mark_metric_readout_support
#print axioms original_actual_computed_native_mark_cutoff_finite_Ck
end SAQG.Sections.Gravity.MaterialGramConnection
