import Gravity.Section09HamiltonPackedExteriorSlope
import Gravity.Section09HamiltonPackedNativeLine

/-! The actual registered packed forward model, including its fixed
exterior reference `B`, has the same exterior slope. The two
reference maps stay fixed as functions, not merely at sampled points. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Filter Matrix
open scoped Topology Matrix ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.Smooth9
open SAQG.Sections.Gravity.Smooth9.RingMask
variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

theorem original_packed_native_exterior_keeps_true_fields
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (Xref ψref : MovingInput→MovingInput) (x : E) (k : F) (t : ℝ) :
    let v := originalPackedExteriorCorrection S T k
    actualPackedImmersion S Xref (x+t • v)=actualPackedImmersion S Xref x ∧
    actualPackedCoordinates S ψref (x+t • v)=actualPackedCoordinates S ψref x := by
  intro v
  have P (q : MovingInput) := original_packed_exterior_read S T k (packedNativeIndex q)
  constructor
  · funext q
    have R : packedMaterialRead S v q=packedMaterialTangent (packedNativeIndex q) 0 := by
      rw [show packedMaterialTangent (packedNativeIndex q) (0:MovingInput)=0
        from map_zero (packedMaterialLinear (packedNativeIndex q))]
      funext i
      exact congrFun (P q) (.inl (.inl i))
    simpa only [smul_zero,add_zero] using original_packed_native_material_line S Xref x v q 0 t R
  · funext q
    have R : packedAxialRead S v q=packedAxialLinear ((fun _ : MovingInput=>(0:Fin 4→ℝ))
        (actualPackedCoordinates S ψref x q)) := by
      rw [map_zero]
      funext i
      exact congrFun (P q) (.inl (.inr i))
    simpa [materialAxialRetreat,materialAxialVelocity] using
      original_packed_native_axial_line S ψref x v q (fun _=>0) t R

theorem original_actual_packed_native_exterior_row_slope
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (p : ChartParameters) (Xref ψref : MovingInput→MovingInput)
    (B : MovingInput→MaterialSmallMatrix×ℝ) (χ : PhysicalTargetWeight)
    (x : E) (k : F) (q : TorusCover) (r : HamiltonPhysicalRow) :
    let v:=originalPackedExteriorCorrection S T k
    let χnative:=fun y=>χ.value (packedNativeIndex y)
    HasDerivAt (fun t : ℝ=>encodeHamiltonPhysical
      (actualPackedHamiltonOutput S p Xref ψref χnative B (x+t • v) (hNormalizedSite q)) r)
      ((1-χ.value q)*T.read k q r) 0 := by
  intro v χnative
  let a:=hNormalizedSite q
  let f:=actualHamiltonPhysicalOutput p (actualPackedImmersion S Xref x) (actualPackedCoordinates S ψref x)
  let c:=actualPackedExterior S B x a
  let b:=decodeHamiltonPhysical (T.read k q)
  have index : packedNativeIndex a=q := spacetimeChart.apply_symm_apply q
  have W : χnative a=χ.value q := congrArg χ.value index
  have E : packedExteriorRead S v a=encodeHamiltonPhysical b := by
    rw [original_Hamilton_encode_decoded_eleven]
    funext i
    change S.read v (packedNativeIndex a) (.inr i)=_
    rw [index]
    exact congrFun (original_packed_exterior_read S T k q) (.inr i)
  have line (t : ℝ) :
      actualPackedHamiltonOutput S p Xref ψref χnative B (x+t • v) a =
        χ.value q • f a+(1-χ.value q) • (c+t • b) := by
    have K := original_packed_native_exterior_keeps_true_fields S T Xref ψref x k t
    have L := original_packed_native_exterior_line S B x v a b t
      (original_Hamilton_decoded_output_metric_symmetric (T.read k q)) E
    unfold actualPackedHamiltonOutput filledOutput
    rw [K.1,K.2,L,W]
  let A:=χ.value q*encodeHamiltonPhysical (f a) r
  let C:=encodeHamiltonPhysical c r
  have Row (t : ℝ) : encodeHamiltonPhysical
      (actualPackedHamiltonOutput S p Xref ψref χnative B (x+t • v) a) r =
      A+(1-χ.value q)*(C+t*T.read k q r) := by
    rw [line]
    have e : encodeHamiltonPhysical b r=T.read k q r :=
      congrFun (original_Hamilton_encode_decoded_eleven (T.read k q)) r
    rw [←e]
    unfold A C encodeHamiltonPhysical
    cases pRow : physicalOutputRow r with
    | none => rfl
    | some row =>
      rcases row with ⟨i,j⟩
      rfl
  have H := ((((hasDerivAt_id (0:ℝ)).mul_const (T.read k q r)).const_add C).const_mul
    (1-χ.value q)).const_add A
  refine (by simpa only [id_eq,one_mul] using H :
    HasDerivAt (fun t : ℝ=>A+(1-χ.value q)*(C+t*T.read k q r))
      ((1-χ.value q)*T.read k q r) 0).congr_of_eventuallyEq (Eventually.of_forall Row)

theorem original_actual_packed_native_exterior_forward_slope
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (U : Set E) (oU : IsOpen U) (Φ : E→F)
    (p : ChartParameters) (Xref ψref : MovingInput→MovingInput)
    (B : MovingInput→MaterialSmallMatrix×ℝ) (χ : PhysicalTargetWeight)
    (nativeRead : ∀ x∈U,∀ q,T.read (Φ x) q =
      encodeHamiltonPhysical (actualPackedHamiltonOutput S p Xref ψref
        (fun y=>χ.value (packedNativeIndex y)) B x (hNormalizedSite q)))
    (x : E) (hx : x∈U) (k : F) (q : TorusCover) (r : HamiltonPhysicalRow) :
    HasDerivAt (fun t : ℝ=>T.read (Φ (x+t • originalPackedExteriorCorrection S T k)) q r)
      ((1-χ.value q)*T.read k q r) 0 := by
  let R := originalPackedExteriorCorrection S T k
  let : IsTopologicalAddGroup E := S.graded.topologicalAdd
  let : ContinuousSMul ℝ E := S.graded.continuousSMul
  let ray := fun t : ℝ=>x+t • R
  have rc : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have r0 : ray 0=x := by simp [ray]
  have U0 : U∈𝓝 (ray 0) := by
    rw [r0]
    exact oU.mem_nhds hx
  have near : ∀ᶠ t in 𝓝 (0:ℝ),ray t∈U := rc.continuousAt.tendsto U0
  refine (original_actual_packed_native_exterior_row_slope S T p Xref ψref B χ x k q r).congr_of_eventuallyEq ?_
  exact near.mono fun t ht=>congrFun (nativeRead (ray t) ht q) r

#print axioms original_packed_native_exterior_keeps_true_fields
#print axioms original_actual_packed_native_exterior_row_slope
#print axioms original_actual_packed_native_exterior_forward_slope
end SAQG.Sections.Gravity.Hamilton09
