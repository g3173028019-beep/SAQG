import Gravity.Section09ActualCorrectionMarkLayout

/-! Literal material, axial-coordinate and exterior-metric correction
rows on one shared raw state. No new analytic estimate is asserted.
The independent exterior mark is just the original forcing slot. -/
noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open FixedCorrectionLayout

variable {E F H I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def FixedCorrectionLayout.rebase (P : E→L[ℝ]F) :
    FixedCorrectionLayout F I→FixedCorrectionLayout E I
  | .zero=>.zero
  | .slot j=>.slot j
  | .add A B=>.add (rebase P A) (rebase P B)
  | .scale r K A=>.scale r (K.rebase P) (rebase P A)
  | .diff i A=>.diff i (rebase P A)

theorem FixedCorrectionLayout.matches_rebase (P : E→L[ℝ]F)
    (d : Fin 4→H) (Y : H→E) {O : Set H} (hO : IsOpen O) (s : ContDiffOn ℝ ∞ Y O)
    {A : FixedCorrectionLayout F I} {B : MaterialLinearExpression H I}
    (m : Matches d (P ∘ Y) O A B) :
    Matches d Y O (A.rebase P) B := by
  induction A generalizing B with
  | zero => cases B <;> exact m
  | slot i => cases B <;> exact m
  | add A B iA iB => cases B <;> first | exact m | exact ⟨iA m.1,iB m.2⟩
  | scale r K A iA => cases B <;> first | exact m |
      exact ⟨K.rebase_registers P hO s m.1,iA m.2⟩
  | diff i A ih => cases B <;> first | exact m | exact ⟨m.1,ih m.2⟩

def fixedLinearCorrectionValue (L : E→L[ℝ]ℝ) : FixedCorrectionKernel E 0 :=
  FixedCorrectionKernel.fromValue L univ isOpen_univ L.contDiff.contDiffOn

theorem original_linear_correction_value_registers (L : E→L[ℝ]ℝ) (d : Fin 4→H) (Y : H→E) (O : Set H) :
    (fixedLinearCorrectionValue L).Registers d Y O (L ∘ Y) :=
  FixedCorrectionKernel.fromValue_registers _ _ _ _ (fun _ _=>mem_univ _)

theorem original_fixed_linear_projection_partial
    (P : E→L[ℝ]F) (ℓ : F→L[ℝ]ℝ) (d : Fin 4→H) (Y : H→E) {O : Set H}
    (hO : IsOpen O) (sY : ContDiffOn ℝ ∞ Y O) (j : Fin 4) :
    ((fixedLinearCorrectionValue (ℓ.comp P)).takePartial j).Registers d Y O
      (fun q=>ℓ (fderiv ℝ (P ∘ Y) q (d j))) := by
  have V := (fixedLinearCorrectionValue (ℓ.comp P)).partial_registers
    (original_linear_correction_value_registers (ℓ.comp P) d Y O) hO sY j
  refine ⟨V.1,?_⟩
  intro q hq
  have s : DifferentiableAt ℝ (P ∘ Y) q :=
    (((P.contDiff.contDiffOn.comp sY (mapsTo_univ _ _)) q hq).contDiffAt
      (hO.mem_nhds hq)).differentiableAt (by simp)
  have h := congrArg (fun f : H→L[ℝ]ℝ=>f (d j)) (ℓ.hasFDerivAt.comp q s.hasFDerivAt).fderiv
  exact h.symm.trans (V.2 hq)

abbrev OriginalCorrectionOutputState :=
  CorrectionProfileBase × (MovingInput × (MaterialSmallMatrix × (ℝ×ℝ)))
abbrev OriginalOutputLayout :=
  FixedCorrectionLayout OriginalCorrectionOutputState (Option (Fin 4×Fin 4))

def outputProfileProjection : OriginalCorrectionOutputState→L[ℝ]CorrectionProfileBase :=
  ContinuousLinearMap.fst ℝ _ _
def outputRestProjection :
    OriginalCorrectionOutputState→L[ℝ](MovingInput × (MaterialSmallMatrix × (ℝ×ℝ))) :=
  ContinuousLinearMap.snd ℝ _ _
def outputMovingXProjection : OriginalCorrectionOutputState→L[ℝ]MovingInput :=
  (ContinuousLinearMap.fst ℝ _ _).comp outputProfileProjection
def outputMovingPhiProjection : OriginalCorrectionOutputState→L[ℝ]MovingInput :=
  (ContinuousLinearMap.fst ℝ _ _).comp outputRestProjection
def outputExteriorProjection : OriginalCorrectionOutputState→L[ℝ]MaterialSmallMatrix :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp outputRestProjection)
def outputEtaProjection : OriginalCorrectionOutputState→L[ℝ]ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp outputRestProjection))
def outputZetaProjection : OriginalCorrectionOutputState→L[ℝ]ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp outputRestProjection))

def nativeExteriorSlotProjection (i j : Fin 4) : MaterialSmallMatrix→L[ℝ]ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

variable (p : ChartParameters) (D : Set MovingInput) (hD : IsOpen D) (F₀ : SmoothPhysicalProfileChart p D)
variable (E₀ : Set MovingInput) (hE : IsOpen E₀)
variable (Q : ∀ q∈E₀,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
variable (B : Set (MovingInput×MovingInput)) (hB : IsOpen B)
variable (M : ContDiffOn ℝ ∞ (movingActualMark p) B)

local notation "axial" => commonOriginalAxialLayout p D hD F₀ E₀ hE Q B hB M
local notation "decoded" => commonOriginalDecodedMetricLayout p D hD F₀ E₀ hE Q

def commonOutputAxialLayout (i : Fin 4) : OriginalOutputLayout :=
  let F := (commonNativeMarkAxial p B hB M i).rebase outputMovingXProjection
  .scale 2 ((fixedLinearCorrectionValue outputZetaProjection).multiply F)
    ((commonOriginalMarkResidualLayout p D hD F₀ E₀ hE Q B hB M).rebase outputProfileProjection)

def commonOutputMaterialLayout (ℓ : MovingInput→L[ℝ]ℝ) : OriginalOutputLayout :=
  .scale 0 (fixedLinearCorrectionValue outputEtaProjection)
    (.add (FixedCorrectionLayout.finSum 13 fun i=>
      .scale 0 (FixedCorrectionKernel.const (ℓ (actualTameMarkBasis i)))
        ((decoded i).relabel some |>.rebase outputProfileProjection))
      (FixedCorrectionLayout.finSum 4 fun i=>
        .scale 1 ((fixedLinearCorrectionValue (ℓ.comp outputMovingXProjection)).takePartial i)
          ((axial i).rebase outputProfileProjection)))

def commonOutputChartLayout (ℓ : MovingInput→L[ℝ]ℝ) : OriginalOutputLayout :=
  FixedCorrectionLayout.finSum 4 fun i=>
    .scale 1 ((fixedLinearCorrectionValue (ℓ.comp outputMovingPhiProjection)).takePartial i)
      (commonOutputAxialLayout p D hD F₀ E₀ hE Q B hB M i)

def commonOutputExteriorLayout (i j : Fin 4) : OriginalOutputLayout :=
  let f := fun i j=>fixedLinearCorrectionValue ((nativeExteriorSlotProjection i j).comp outputExteriorProjection)
  let ξ := commonOutputAxialLayout p D hD F₀ E₀ hE Q B hB M
  .add (.slot (some (i,j))) (FixedCorrectionLayout.finSum 4 fun k=>.add
    (.scale 1 ((f i j).takePartial k) (ξ k))
    (.add (.scale 0 (f k j) (.diff i (ξ k))) (.scale 0 (f i k) (.diff j (ξ k)))))

variable {X : H→MovingInput} {R : H→CorrectionBackgroundProfile} {d : Fin 4→H} {O : Set H}
variable (φ : H→MovingInput) (e : H→MaterialSmallMatrix) (η ζ : H→ℝ)
variable (regP : ActualMovingProfileRegion p X R d O D)
variable (decReg : MapsTo X O (originalNativeDecoderSafe p E₀))
variable (markReg : MapsTo (actualMovingMarkJet X (d 3)) O B)
variable (rank : ∀ q∈O,actualMovingMarkAxialDet p X d q≠0)
variable (sφ : ContDiffOn ℝ ∞ φ O) (se : ContDiffOn ℝ ∞ e O)
variable (sη : ContDiffOn ℝ ∞ η O) (sζ : ContDiffOn ℝ ∞ ζ O)

local notation "Y" => (fun q=>((X q,R q),(φ q,(e q,(η q,ζ q)))))
local notation "N" => nativeCorrectionProjectedProfile p X d R
local notation "fit" => Matches d Y O

private theorem original_output_same_profile_smooth (regP : ActualMovingProfileRegion p X R d O D)
    (sφ : ContDiffOn ℝ ∞ φ O) (se : ContDiffOn ℝ ∞ e O)
    (sη : ContDiffOn ℝ ∞ η O) (sζ : ContDiffOn ℝ ∞ ζ O) : ContDiffOn ℝ ∞ Y O :=
  (regP.X_smooth.prodMk regP.R_smooth).prodMk (sφ.prodMk (se.prodMk (sη.prodMk sζ)))

include regP decReg markReg rank sφ se sη sζ

private theorem original_output_axial_unweighted_layout (i : Fin 4) :
    fit ((axial i).rebase outputProfileProjection)
      (actualMovingRegisteredCorrectionAxialExpression p X d N (fun _=>1) i) := by
  exact FixedCorrectionLayout.matches_rebase outputProfileProjection d Y regP.open_source
    (original_output_same_profile_smooth p D φ e η ζ regP sφ se sη sζ)
    (original_live_actual_axial_fixed_layout p D hD F₀ E₀ hE Q B hB M regP decReg markReg rank i)

private theorem original_output_axial_scaled_layout (i : Fin 4) :
    fit (commonOutputAxialLayout p D hD F₀ E₀ hE Q B hB M i)
      (actualMovingRegisteredCorrectionAxialExpression p X d N ζ i) := by
  have sY := original_output_same_profile_smooth p D φ e η ζ regP sφ se sη sζ
  let K := commonNativeMarkAxial p B hB M i
  have A := K.rebase_registers outputMovingXProjection regP.open_source sY
    (original_common_native_mark_axial_readback p X d regP.open_source hB regP.X_smooth M markReg rank i)
  have C := (fixedLinearCorrectionValue outputZetaProjection).multiply_registers
    (K.rebase outputMovingXProjection)
    (original_linear_correction_value_registers outputZetaProjection d Y O) A
  refine ⟨C,?_⟩
  exact FixedCorrectionLayout.matches_rebase outputProfileProjection d Y regP.open_source sY
    (original_live_actual_mark_residual_fixed_layout p D hD F₀ E₀ hE Q B hB M regP decReg markReg)

theorem original_actual_material_output_fixed_layout (ℓ : MovingInput→L[ℝ]ℝ) :
    fit (commonOutputMaterialLayout p D hD F₀ E₀ hE Q B hB M ℓ)
      (actualMovingRegisteredCorrectionXExpression p X d N η ℓ) := by
  have sY := original_output_same_profile_smooth p D φ e η ζ regP sφ se sη sζ
  unfold commonOutputMaterialLayout actualMovingRegisteredCorrectionXExpression
  refine ⟨original_linear_correction_value_registers outputEtaProjection d Y O,?_,?_⟩
  · apply matches_finSum
    intro i
    refine ⟨FixedCorrectionKernel.const_registers (ℓ (actualTameMarkBasis i)) d Y O,?_⟩
    exact FixedCorrectionLayout.matches_rebase outputProfileProjection d Y regP.open_source sY
      (matches_relabel d (fun q=>(X q,R q)) O some
        (original_live_actual_decoded_correction_fixed_layout p D hD F₀ regP E₀ hE Q decReg i))
  · apply matches_finSum
    intro i
    exact ⟨original_fixed_linear_projection_partial outputMovingXProjection ℓ d Y regP.open_source sY i,
      original_output_axial_unweighted_layout p D hD F₀ E₀ hE Q B hB M φ e η ζ regP decReg markReg rank sφ se sη sζ i⟩

theorem original_actual_chart_output_fixed_layout (ℓ : MovingInput→L[ℝ]ℝ) :
    fit (commonOutputChartLayout p D hD F₀ E₀ hE Q B hB M ℓ)
      (actualMovingRegisteredCorrectionChartExpression p X φ d N ζ ℓ) := by
  have sY := original_output_same_profile_smooth p D φ e η ζ regP sφ se sη sζ
  unfold commonOutputChartLayout actualMovingRegisteredCorrectionChartExpression
  apply matches_finSum
  intro i
  exact ⟨original_fixed_linear_projection_partial outputMovingPhiProjection ℓ d Y regP.open_source sY i,
    original_output_axial_scaled_layout p D hD F₀ E₀ hE Q B hB M φ e η ζ regP decReg markReg rank sφ se sη sζ i⟩

theorem original_actual_exterior_output_fixed_layout (i j : Fin 4) :
    fit (commonOutputExteriorLayout p D hD F₀ E₀ hE Q B hB M i j)
      (actualMovingRegisteredCorrectionExteriorExpression p X e d N ζ i j) := by
  have sY := original_output_same_profile_smooth p D φ e η ζ regP sφ se sη sζ
  let K := fun i j=>fixedLinearCorrectionValue ((nativeExteriorSlotProjection i j).comp outputExteriorProjection)
  have Kr (i j : Fin 4) : (K i j).Registers d Y O (fun q=>e q i j) :=
    original_linear_correction_value_registers ((nativeExteriorSlotProjection i j).comp outputExteriorProjection) d Y O
  have Kd (i j k : Fin 4) : ((K i j).takePartial k).Registers d Y O
      (fun q=>fderiv ℝ (fun x=>e x i j) q (d k)) :=
    (K i j).partial_registers (Kr i j) regP.open_source sY k
  have ξ := original_output_axial_scaled_layout p D hD F₀ E₀ hE Q B hB M φ e η ζ regP decReg markReg rank sφ se sη sζ
  unfold commonOutputExteriorLayout actualMovingRegisteredCorrectionExteriorExpression
  refine ⟨rfl,?_⟩
  apply matches_finSum
  intro k
  exact ⟨⟨Kd i j k,ξ k⟩,⟨⟨Kr k j,⟨rfl,ξ k⟩⟩,⟨Kr i k,⟨rfl,ξ k⟩⟩⟩⟩

#print axioms original_actual_material_output_fixed_layout
#print axioms original_actual_chart_output_fixed_layout
#print axioms original_actual_exterior_output_fixed_layout

end SAQG.Sections.Gravity.MaterialGramConnection
