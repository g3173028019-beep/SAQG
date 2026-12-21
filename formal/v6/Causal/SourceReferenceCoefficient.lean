import Causal.ActualStationarySchur

/-! Exact comparison of the verified actual nonsymmetric length Hessian
with the manuscript's closed coefficient at x=1 and y=2 only. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2500000

def sourceReferenceMetricSqRat (i : Link) : ℚ :=
  let p := obliqueReferencePoint ℚ (.shell i)
  referenceMetric p p
def sourceReferenceEquatorRat : ℚ := equatorSum sourceReferenceMetricSqRat/3
def sourceReferencePolesRat : ℚ := poleSum sourceReferenceMetricSqRat/2
def sourceReferenceARat : ℚ := referenceSquared ℚ .old .new
def sourceReferenceLRat : ℚ := sourceReferenceEquatorRat+2*sourceReferenceARat
def sourceReferenceHRat : ℚ := 2*sourceReferenceEquatorRat+sourceReferencePolesRat+6*sourceReferenceARat
def sourceReferenceVolumeSqRat : ℚ := (3/4)*(normalizedReferenceLambda-1)/sourceReferenceARat
def sourceReferenceSchurRat : ℚ := -9*sourceReferenceLRat^2/(16*sourceReferenceHRat)

theorem exact_source_reference_parameters :
    sourceReferenceEquatorRat=749650637/750000000 ∧
    sourceReferencePolesRat=499550819/500000000 ∧
    sourceReferenceARat=91/50000 ∧
    sourceReferenceLRat=752380637/750000000 ∧
    sourceReferenceHRat=902727001/300000000 := by
  decide +kernel

theorem exact_source_reference_coefficient :
    -(referencePoleCoefficientRat 1*referencePoleCoefficientRat 2)/referencePoleCoefficientRat 0 =
      sourceReferenceSchurRat ∧
    sourceReferenceSchurRat = -1698229868797577307/9027270010000000000 := by
  decide +kernel

def sourceReferenceStep (c : ℝ) (hc : 0<c) : StepGeometry ℝ where
  sqrtA := √(sourceReferenceARat:ℝ)
  equator := (sourceReferenceEquatorRat:ℝ)
  poles := (sourceReferencePolesRat:ℝ)
  volume := √(sourceReferenceVolumeSqRat:ℝ)
  charge := c
  x := 1
  y := 2
  sqrtA_pos := Real.sqrt_pos.2 (by rw [exact_source_reference_parameters.2.2.1]; norm_num)
  equator_pos := by rw [exact_source_reference_parameters.1]; norm_num
  poles_pos := by rw [exact_source_reference_parameters.2.1]; norm_num
  volume_pos := Real.sqrt_pos.2 (by exact_mod_cast (show 0<sourceReferenceVolumeSqRat by decide +kernel))
  charge_pos := hc
  x_pos := by norm_num
  ordered := by norm_num

theorem actual_source_reference_a (c : ℝ) (hc : 0<c) :
    (sourceReferenceStep c hc).a=(sourceReferenceARat:ℝ) := by
  unfold StepGeometry.a sourceReferenceStep
  exact Real.sq_sqrt (by rw [exact_source_reference_parameters.2.2.1]; norm_num)

theorem actual_source_reference_l (c : ℝ) (hc : 0<c) :
    (sourceReferenceStep c hc).L=(sourceReferenceLRat:ℝ) := by
  unfold StepGeometry.L
  rw [actual_source_reference_a]
  change (sourceReferenceEquatorRat:ℝ)+(sourceReferenceARat:ℝ)*1*2=(sourceReferenceLRat:ℝ)
  unfold sourceReferenceLRat
  push_cast
  ring

theorem actual_source_reference_h (c : ℝ) (hc : 0<c) :
    (sourceReferenceStep c hc).H=(sourceReferenceHRat:ℝ) := by
  unfold StepGeometry.H
  rw [actual_source_reference_a]
  change 2*(sourceReferenceEquatorRat:ℝ)+(sourceReferencePolesRat:ℝ)+3*(sourceReferenceARat:ℝ)*1*2 =
    (sourceReferenceHRat:ℝ)
  unfold sourceReferenceHRat
  push_cast
  ring

theorem actual_source_reference_volume_times_d (c : ℝ) (hc : 0<c) :
    (sourceReferenceStep c hc).volume*(sourceReferenceStep c hc).D=√referenceCellVolumeSquare := by
  have A : 0≤(sourceReferenceARat:ℝ) := by rw [exact_source_reference_parameters.2.2.1]; norm_num
  have B : 0≤(sourceReferenceVolumeSqRat:ℝ) := by
    exact_mod_cast (show 0≤sourceReferenceVolumeSqRat by decide +kernel)
  have V : (sourceReferenceVolumeSqRat:ℝ)*(sourceReferenceARat:ℝ)=referenceCellVolumeSquare := by
    have R : sourceReferenceVolumeSqRat*sourceReferenceARat=2999/400000000 := by decide +kernel
    have T := congrArg (fun q : ℚ => (q:ℝ)) R
    push_cast at T
    exact T
  unfold StepGeometry.D
  change √(sourceReferenceVolumeSqRat:ℝ)*(√(sourceReferenceARat:ℝ)*(2-1))=_
  rw [show (2:ℝ)-1=1 by norm_num,mul_one,← Real.sqrt_mul B,V]

theorem actual_source_reference_mixed_value (c : ℝ) (hc : 0<c) :
    (sourceReferenceStep c hc).mixed =
      (c/√referenceCellVolumeSquare)*(sourceReferenceSchurRat:ℝ) := by
  rw [StepGeometry.schur_mixed_formula]
  unfold StepGeometry.mixedClosed
  rw [actual_source_reference_l,actual_source_reference_h]
  have E : 16*(sourceReferenceStep c hc).volume*(sourceReferenceStep c hc).D =
      16*√referenceCellVolumeSquare := by
    rw [mul_assoc,actual_source_reference_volume_times_d]
  rw [E]
  change -(9*c*(sourceReferenceLRat:ℝ)^2)/(16*√referenceCellVolumeSquare*(sourceReferenceHRat:ℝ)) = _
  unfold sourceReferenceSchurRat
  push_cast
  have p : √referenceCellVolumeSquare≠0 := Real.sqrt_ne_zero'.2 (by norm_num [referenceCellVolumeSquare])
  have q : (sourceReferenceHRat:ℝ)≠0 := by rw [exact_source_reference_parameters.2.2.2.2]; norm_num
  field_simp [p,q]

theorem exact_actual_reduced_source_mixed (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (C : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) :
    actualReducedUVMixed c a ψ=(sourceReferenceStep c hc).mixed := by
  rw [actual_stationary_reduced_uv_mixed c a hc ψ Z C S,actual_source_reference_mixed_value]
  let r := c/√referenceCellVolumeSquare
  have R (j : Fin 3) : actualPoleRowAtRef c j=r*(referencePoleCoefficientRat j:ℝ) := by
    unfold actualPoleRowAtRef r
    ring
  rw [R,R,R]
  have p : √referenceCellVolumeSquare≠0 := Real.sqrt_ne_zero'.2 (by norm_num [referenceCellVolumeSquare])
  have q : (referencePoleCoefficientRat 0:ℝ)≠0 := by norm_num [referencePoleCoefficientRat]
  have h : r≠0 := div_ne_zero hc.ne' p
  have T := congrArg (fun q : ℚ => (q:ℝ)) exact_source_reference_coefficient.1
  push_cast at T
  rw [← T]
  change -(r*(referencePoleCoefficientRat 1:ℝ)*(r*(referencePoleCoefficientRat 2:ℝ)))/
    (r*(referencePoleCoefficientRat 0:ℝ)) =
    r*(-((referencePoleCoefficientRat 1:ℝ)*(referencePoleCoefficientRat 2:ℝ))/(referencePoleCoefficientRat 0:ℝ))
  field_simp [h,q]

def actualOldControlRead (d : NorthLengthVariation) : LinkData ℝ := fun i => d (oldLengthSlot i)
def actualNewControlRead (d : NorthLengthVariation) : LinkData ℝ := fun i => d (newLengthSlot i)

def actualPhysicalUV (q : UVEndpoint) : UVEndpoint := (q.1,2*q.2)

theorem actual_reference_uses_source_Q_coordinates (q : UVEndpoint) (u : ℝ) :
    physicalQ 1 (actualOldControlRead (actualLengthSlice (actualPhysicalUV q,u)))=q.1 ∧
    physicalQ 2 (actualNewControlRead (actualLengthSlice (actualPhysicalUV q,u)))=q.2 := by
  simp only [actual_length_slice_value,actualPhysicalUV]
  norm_num [physicalQ,gaugeInvariant,poleSum,equatorSum,actualOldControlRead,actualNewControlRead,oldUControl,
    newVControl,oldLengthSlot,newLengthSlot,northPoleImpulse,referenceControl,referenceControlSlot,
    Pi.single_apply,Pi.add_apply,Pi.smul_apply,Fin.ext_iff]

#print axioms exact_source_reference_coefficient
#print axioms exact_actual_reduced_source_mixed
#print axioms actual_reference_uses_source_Q_coordinates
end
end SAQG.Causal.FacetTransport
