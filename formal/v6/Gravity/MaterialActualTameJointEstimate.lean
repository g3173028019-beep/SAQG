import Gravity.MaterialActualTameJointNative

/-! The same actual metric-and-mark native lift at identity axial
coordinates, with a finite joint C^k bound and no support enlargement. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open MaterialLinearExpression

theorem original_actual_tame_native_joint_support
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (C h : MovingInput→MaterialSmallMatrix)
    (m : MovingInput→ℝ) (z : MovingInput→MovingInput×MovingInput)
    (dy : MovingInput) (Xt Xz : MovingInput→MovingInput) (ell : MovingInput→L[ℝ]ℝ)
    (χ : MovingInput→ℝ) :
    tsupport (fun x=>χ x*ell (actualTameNativeJointLift p d N C h m z dy Xt Xz x)) ⊆
      tsupport h ∪ tsupport m := by
  apply closure_minimal _ ((isClosed_tsupport h).union (isClosed_tsupport m))
  intro x hx
  by_contra no
  have h0 : x∉tsupport h := fun hx=>no (Or.inl hx)
  have m0 : x∉tsupport m := fun hx=>no (Or.inr hx)
  have y0 : actualMaterialLocalMetricTest p.κ (movingLaboratory p) (movingU p) (movingInv p)
      d N C h x=0 := image_eq_zero_of_notMem_tsupport (fun v=>h0
        (original_actual_material_local_metric_test_support p.κ (movingLaboratory p)
          (movingU p) (movingInv p) d N C h v))
  have v0 : actualDecodedMaterialMetricTest p d N C h x=0 := by
    rw [actualDecodedMaterialMetricTest,y0]
    have r0 : tangentReadings (0:Tangent)=0 := tangentReadingLinear.map_zero
    simp [decodedOffsetLift,r0]
  have q0 : actualNativeDirectionalMarkVariation p z (actualDecodedMaterialMetricTest p d N C h) dy x=0 := by
    let f := fun q=>(1:ℝ)*actualNativeDirectionalMarkVariation p z
      (actualDecodedMaterialMetricTest p d N C h) dy q
    have nf : x∉tsupport f := fun y=>h0
      (original_actual_native_mark_metric_readout_support p d N C h z dy (fun _=>1) y)
    have s : f x=0 := image_eq_zero_of_notMem_tsupport nf
    simpa only [f,one_mul] using s
  have e : actualTameNativeJointLift p d N C h m z dy Xt Xz x=0 := by
    unfold actualTameNativeJointLift actualTameNativeAxialCorrection
    dsimp only
    rw [v0,image_eq_zero_of_notMem_tsupport m0,q0]
    have o0 : offsetDirection 0=0 := rfl
    rw [o0,sub_zero,mul_zero,mul_zero,zero_smul,zero_smul,add_zero,add_zero]
  apply hx
  change χ x * ell (actualTameNativeJointLift p d N C h m z dy Xt Xz x)=0
  rw [e,map_zero,mul_zero]

theorem original_actual_computed_native_joint_cutoff_finite_Ck
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : MovingInput→Fin 9→Tangent) (z : MovingInput→MovingInput×MovingInput)
    (dy : MovingInput) (Xt Xz : MovingInput→MovingInput) (ell : MovingInput→L[ℝ]ℝ)
    (χ : MovingInput→ℝ) {O K : Set MovingInput} (hO : IsOpen O)
    (hK : IsCompact K) (sub : K⊆O)
    (aF : ∀ q∈O,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (aN : ∀ q∈O,∀ i,AnalyticTangent (fun x=>N x i) q)
    (gRank : ∀ q∈O,(actualMaterialGramArray p.κ (movingLaboratory p) (movingU p) (movingInv p) d q).det≠0)
    (nRank : ∀ q∈O,(actualMaterialNineNormalMatrix p.κ (movingLaboratory p) (movingU p) (movingInv p)
      q d (N q)).det≠0) (dRank : ∀ q∈O,(offsetDecodedMatrix p q).det≠0)
    (aRank : ∀ q∈O,actualTameNativeAxialDet p z dy Xt Xz q≠0)
    (hz : ∀ q∈O,AnalyticAt ℝ z q)
    (hm : ∀ q∈O,AnalyticAt ℝ (movingActualMark p) (z q))
    (ht : ∀ q∈O,ContDiffAt ℝ ∞ Xt q) (hx : ∀ q∈O,ContDiffAt ℝ ∞ Xz q)
    (hχ : ContDiffOn ℝ ∞ χ O) (k : ℕ) :
    let C := fun x=>actualMaterialMissingArray p.κ (movingLaboratory p) (movingU p) (movingInv p) x d (N x)
    (∀ q∈O,(C q).det≠0) →
    (∀ q∈O,actualMetricCurlDenominator d C
      (actualMaterialRaisedSymbols p.κ (movingLaboratory p) (movingU p) (movingInv p) d) q≠0) →
    ∃ L≥0,∀ (h : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ),
      (∀ i j,ContDiffOn ℝ ∞ (fun x=>h x i j) O) →
      ContDiffOn ℝ ∞ m O →
      ∀ B≥0,(∀ x∈K,∀ i n,n≤k+3 → ‖iteratedFDeriv ℝ n (actualJointMetricMarkSlots h m i) x‖≤B) →
      let Y := fun x=>χ x*ell (actualTameNativeJointLift p d N C h m z dy Xt Xz x)
      (∀ x∈K,∀ j≤k,‖iteratedFDeriv ℝ j Y x‖≤L*B) ∧ tsupport Y⊆tsupport h∪tsupport m := by
  intro C cRank curl
  let E := actualTameNativeJointExpression p d N C z dy Xt Xz ell
  have ec (j : Fin 13) := original_computed_metric_expression_coefficients p.κ
    (movingLaboratory p) (movingU p) (movingInv p) d N (actualTameNativeReading j) O
    aF aN gRank nRank cRank curl
  have eD (j : Fin 13) : SmoothCoefficients O (actualTameDecodedMetricExpression p d N C j) :=
    original_actual_tame_decoded_metric_coefficients p d N C j O aF dRank (fun j=>
      actualMetricExpression_coefficients_smooth p.κ (movingLaboratory p)
        (movingU p) (movingInv p) d N C (actualTameNativeReading j) O (ec j))
  have eM : SmoothCoefficients O (actualTameMarkReadoutExpression p d N C z dy) :=
    original_actual_tame_mark_readout_coefficients p d N C z dy O eD hz hm
  have eS : SmoothCoefficients O E := original_actual_tame_native_joint_coefficients
    p d N C z dy Xt Xz ell O eD eM
    (fun q hq=>(hz q hq).contDiffAt.of_le le_top)
    (fun q hq=>(hm q hq).contDiffAt.of_le le_top) ht hx aRank
  have er : order E≤3 := original_actual_tame_native_joint_expression_order p d N C z dy Xt Xz ell
  obtain ⟨L,L0,Q⟩ := cutoff_finite_compact_Ck_bound E χ hO hK sub eS hχ k
  refine ⟨L,L0,?_⟩
  intro h m hh hmark B B0 bounds Y
  have heq : EqOn (fun x=>χ x*eval (actualJointMetricMarkSlots h m) E x) Y O := fun x hx=>
    congrArg (fun a : ℝ=>χ x*a) (original_actual_tame_native_joint_expression_exact
      p d N C h m z dy Xt Xz ell hO gRank hx)
  have hb : ∀ q∈K,∀ i n,n≤k+order E → ‖iteratedFDeriv ℝ n (actualJointMetricMarkSlots h m i) q‖≤B :=
    fun q hq i n hn=>bounds q hq i n (hn.trans (Nat.add_le_add_left er k))
  have nh (i : Option (Fin 4×Fin 4)) : ContDiffOn ℝ ∞ (actualJointMetricMarkSlots h m i) O :=
    Option.casesOn i hmark (fun j=>hh j.1 j.2)
  refine ⟨?_,original_actual_tame_native_joint_support p d N C h m z dy Xt Xz ell χ⟩
  intro x hx j hj
  have ex := sub hx
  have FDerivEq :
      iteratedFDeriv ℝ j (fun y=>χ y*eval (actualJointMetricMarkSlots h m) E y) x=iteratedFDeriv ℝ j Y x :=
    (iteratedFDerivWithin_of_isOpen j hO ex).symm.trans
      ((iteratedFDerivWithin_congr heq ex j).trans (iteratedFDerivWithin_of_isOpen j hO ex))
  rw [←FDerivEq]
  exact Q (actualJointMetricMarkSlots h m) nh B B0 hb x hx j hj

#print axioms original_actual_tame_native_joint_support
#print axioms original_actual_computed_native_joint_cutoff_finite_Ck
end SAQG.Sections.Gravity.MaterialGramConnection
