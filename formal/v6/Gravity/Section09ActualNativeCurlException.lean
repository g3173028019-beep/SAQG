import Gravity.Section09ActualCurlFourthJet
import Gravity.Section09NativeFourthProjectionRank
import Gravity.MaterialActualMissingContractionArray

/-! The actual two-input corrected-normal matrix has a compact, null
exceptional curve in the physical affine curl prediction. The pure
temporal history identification is a separate checked derivative step. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCurl SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Quantum.CompactReference
open Filter Set Matrix MeasureTheory
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

structure ActualFourthAngularInput (H : Type*) where
  F : H→Laboratory
  U : H→M3
  Ui : H→M3
  N : H→Fin 9→Tangent
  dir : Fin 4→H
  Γ : MaterialSymbols H
  parameters : ChartParameters
  point : ℝ→H
  lower : ℝ→LowerCKJet
  completion : ℝ→Tangent

def ActualFourthAngularInput.Cfield (I : ActualFourthAngularInput H) : H→MaterialSmallMatrix :=
  fun x=>actualMaterialMissingArray I.parameters.κ I.F I.U I.Ui x I.dir (I.N x)

def ActualFourthAngularInput.E (I : ActualFourthAngularInput H) (y : ℝ) (i : Fin 3) : Tangent :=
  I.N (I.point y) (Fin.natAdd 6 i)

def ActualFourthAngularInput.D (I : ActualFourthAngularInput H) (y : ℝ) : MixedNormalResponse :=
  Matrix.of fun A i=>targetPair I.parameters.κ (I.E y A)
    (secondForm I.F I.U I.Ui (I.dir 0) (I.dir i.succ) (I.point y))

def ActualFourthAngularInput.J (I : ActualFourthAngularInput H) (y : ℝ) : RingControls→ₗ[ℝ]SpatialCurl :=
  (actualNativeComplementNormalProjection I.parameters.κ (I.E y)).comp
    (originalNativeFourthTangent I.parameters (I.lower y) (I.completion y))

def ActualFourthAngularInput.f (I : ActualFourthAngularInput H) (y : ℝ) : SpatialCurl :=
  materialPhysicalCurlRow I.dir I.Cfield I.Γ (I.point y)

def ActualFourthAngularInput.G (I : ActualFourthAngularInput H) (y : ℝ) : CurlResponse :=
  actualFourthJetCurlMatrix (I.Cfield (I.point y)) (I.D y) (I.J y)

theorem original_actual_native_fourth_response_rank_two (I : ActualFourthAngularInput H)
    (y : ℝ) (ndC : (I.Cfield (I.point y)).det≠0) (ndD : (I.D y).det≠0)
    (ndCK : (analyticCKMatrix I.parameters (I.lower y) (I.completion y)).det≠0)
    (e : Fin 3→FieldOffsets)
    (decode : ∀ i,offsetTangentLinear I.parameters (I.lower y).point (e i)=I.E y i)
    (prior : ∀ i (j : Fin 10),actualCKMap I.parameters (I.lower y) (I.completion y)
      (e i) (Fin.castAdd 3 j)=0)
    (ndE : (Matrix.of (fun i j : Fin 3=>targetPair I.parameters.κ (I.E y j) (I.E y i))).det≠0) :
    Function.Injective (I.G y).mulVec := by
  exact actual_fourth_jet_curl_has_rank_two _ _ _ ndC ndD rfl
    (original_actual_native_fourth_normal_projection_injective _ _ _ _ e decode prior ndCK ndE)

private theorem actual_response_smooth_on_material_inputs
    (C : ℝ→CurlResidual) (M : ℝ→MixedNormalResponse)
    (J : ℝ→RingControls→ₗ[ℝ]SpatialCurl)
    (y : ℝ) (c : MaterialSmoothRows C y) (d : MaterialSmoothRows M y)
    (ndC : (C y).det≠0) (ndD : (M y).det≠0)
    (j : ∀ (v : RingControls) i,ContDiffAt ℝ ∞ (fun y=>(J y v) i) y) :
    MaterialSmoothRows (fun y=>actualFourthJetCurlMatrix (C y) (M y) (J y)) y := by
  intro i k
  let G := fun y=>actualFourthJetCurlMatrix (C y) (M y) (J y)
  let v : RingControls := Pi.single k 1
  have letter (q : ℝ) : G q i k=(G q *ᵥ v) i := by
    rw [show v=Pi.single k 1 from rfl,Matrix.mulVec_single_one]
    rfl
  have dI := d.inv ndD
  have cI := c.inv ndC
  have D (i : Fin 3) : ContDiffAt ℝ ∞
      (fun q=>((-(1/2):ℝ) • ((M q)⁻¹ *ᵥ J q v)) i) y :=
    contDiffAt_const.mul (dI.mulVec (j v) i)
  have E (i : Fin 4) : ContDiffAt ℝ ∞
      (fun q=>embedSpatial ((-(1/2):ℝ) • ((M q)⁻¹ *ᵥ J q v)) i) y := by
    cases i using Fin.cases
    · simp only [embedSpatial_zero_index]; exact contDiffAt_const
    · exact D _
  have expr : (fun q=>G q i k)=
      fun q=>-((C q)⁻¹ *ᵥ embedSpatial ((-(1/2):ℝ) • ((M q)⁻¹ *ᵥ J q v))) i.succ := by
    funext q
    rw [letter]
    exact congrFun (actual_fourth_jet_curl_matrix_evaluate _ _ _ v) i
  change ContDiffAt ℝ ∞ (fun q=>G q i k) y
  rw [expr]
  exact (cI.mulVec E i.succ).neg

theorem original_actual_native_fourth_response_smooth (I : ActualFourthAngularInput H)
    (y : ℝ) (c : MaterialSmoothRows (fun y=>I.Cfield (I.point y)) y)
    (d : MaterialSmoothRows I.D y) (ndC : (I.Cfield (I.point y)).det≠0) (ndD : (I.D y).det≠0)
    (j : ∀ (v : RingControls) i,ContDiffAt ℝ ∞ (fun y=>(I.J y v) i) y) :
    MaterialSmoothRows I.G y :=
  actual_response_smooth_on_material_inputs _ _ _ y c d ndC ndD j

theorem original_actual_native_fourth_control_compact_exception
    (I : ActualFourthAngularInput H)
    (f1 : ∀ i,ContDiffOn ℝ 1 (fun y=>I.f y i) angularRing)
    (regular : ∀ y∈angularRing,
      (I.Cfield (I.point y)).det≠0 ∧ (I.D y).det≠0 ∧
      (analyticCKMatrix I.parameters (I.lower y) (I.completion y)).det≠0 ∧
      (Matrix.of (fun i j : Fin 3=>targetPair I.parameters.κ (I.E y j) (I.E y i))).det≠0)
    (frames : ∀ y∈angularRing,∃ e : Fin 3→FieldOffsets,
      (∀ i,offsetTangentLinear I.parameters (I.lower y).point (e i)=I.E y i) ∧
      ∀ i (j : Fin 10),actualCKMap I.parameters (I.lower y) (I.completion y)
        (e i) (Fin.castAdd 3 j)=0)
    (coefficients : ∀ y∈angularRing,
      MaterialSmoothRows (fun y=>I.Cfield (I.point y)) y ∧ MaterialSmoothRows I.D y ∧
      (∀ (v : RingControls) i,ContDiffAt ℝ ∞ (fun y=>(I.J y v) i) y)) :
    (∀ y∈angularRing,Function.Injective (I.G y).mulVec) ∧
    volume (angularCurlBad I.f I.G)=0 ∧
    (∀ r>0,∃ τ : RingControls,‖τ‖<r ∧
      ∃ m>0,∀ y∈angularRing,m≤totalSquaredCurl I.f I.G τ y) := by
  have nd (y : ℝ) (hy : y∈angularRing) : Function.Injective (I.G y).mulVec := by
    obtain ⟨c,d,l,e⟩ := regular y hy
    obtain ⟨u,dec,prior⟩ := frames y hy
    exact original_actual_native_fourth_response_rank_two I y c d l u dec prior e
  have g1 (i : Fin 3) (k : Fin 2) : ContDiffOn ℝ 1 (fun y=>I.G y i k) angularRing := by
    intro y hy
    obtain ⟨c,d,_,_⟩ := regular y hy
    obtain ⟨C,D,J⟩ := coefficients y hy
    exact ((original_actual_native_fourth_response_smooth I y C D c d J i k).of_le
      (by simp)).contDiffWithinAt
  exact ⟨nd,original_angular_bad_controls_have_zero_area _ _ f1 g1 nd,
    fun r hr=>original_arbitrarily_small_regular_angular_controls _ _ f1 g1 nd r hr⟩

#print axioms original_actual_native_fourth_response_rank_two
#print axioms original_actual_native_fourth_response_smooth
#print axioms original_actual_native_fourth_control_compact_exception
end
end SAQG.Sections.Gravity.MaterialGramConnection
