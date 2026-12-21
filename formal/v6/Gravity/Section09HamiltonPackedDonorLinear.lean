import Gravity.Section09HamiltonPackedDonorCollar
import Gravity.Section09HamiltonPackedDonorInput

/-! The original already-weighted donor correction is an exact
linear section-valued map for one current site. Its readback is
the actual normalized W and moved −ξ, never a mask times an
unrestricted computed displacement. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Filter Metric Matrix
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
open MaterialLinearExpression

structure ValidPackedDonor where
  L : Moving9.Site MovingInput
  region : Set MovingInput
  valid : L.Valid region
  Ψ : TorusCover→TorusCover
  Φ : TorusCover→TorusCover
  left : Function.LeftInverse Φ Ψ
  right : Function.RightInverse Φ Ψ
  smoothΨ : ContDiff ℝ ∞ Ψ
  smoothΦ : ContDiff ℝ ∞ (hActualAxialMap Φ)
  dual : Fin 4→MovingInput→L[ℝ]ℝ
  θ : TorusCover→ℝ
  wgt : MovingInput→ℝ
  smoothWeight : ContDiff ℝ ∞ wgt
  projection : ∀ q∈tsupport wgt,spacetimeChart q.1∈tsupport θ
  inside : transportedTargetSupport (hActualAxialMap Φ) wgt⊆region
  center : TorusCover
  radius : ℝ
  slack : ℝ
  slackNonneg : 0≤slack
  support : tsupport θ ⊆ closedBall center radius
  moved : ∀ x,dist (Ψ x) x≤slack
  small : radius+slack<1/2
  xCoeff : ∀ j, (actualMovingRegisteredCorrectionXExpression L.p L.X L.d L.N
    (fun _=>1)
    (((LinearMap.proj j).comp (packedMaterialLinear 0)).toContinuousLinearMap)).SmoothCoefficients region
  axialCoeff : ∀ j,(actualMovingRegisteredCorrectionAxialExpression L.p L.X L.d L.N
    (fun _=>1) j).SmoothCoefficients region

variable {F E : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
namespace ValidPackedDonor

def H (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) :=
  actualPreparedDonorMetric T D.Φ D.L.d D.dual D.wgt k
def M (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) :=
  actualPreparedDonorMark T D.wgt k

def W (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) : MovingInput→MovingInput := by
  classical
  exact extendCorrectionByZero D.region (D.L.correction (D.H T k) (D.M T k))

def ξ (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) : MovingInput→Fin 4→ℝ := by
  classical
  exact extendCorrectionByZero D.region (D.L.shift (D.H T k) (D.M T k))

def raw (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) :=
  periodizedNativeDonor D.Ψ (D.W T k) (D.ξ T k)

theorem Hsmooth (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) (q : MovingInput) :
    MaterialSmoothRows (D.H T k) q :=
  original_prepared_donor_metric_smooth T D.Φ D.smoothΦ D.L.d D.dual D.wgt D.smoothWeight k q

theorem Msmooth (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) : ContDiff ℝ ∞ (D.M T k) :=
  original_prepared_donor_mark_smooth T D.wgt D.smoothWeight k

theorem nativeCombine (D : ValidPackedDonor) (T : PhysicalTarget F) (a : ℝ) (k l : F)
    (q : MovingInput) :
    D.W T (a • k+l) q=a • D.W T k q+D.W T l q ∧
      D.ξ T (a • k+l) q=a • D.ξ T k q+D.ξ T l q := by
  classical
  by_cases hq : q∈D.region
  · simp only [W,ξ,extendCorrectionByZero,hq,ite_true,H,M,
      original_prepared_donor_metric_combine,original_prepared_donor_mark_combine]
    let A := fun k=>D.L.correction (D.H T k) (D.M T k) q
    have P (j : HamiltonCoord) : packedMaterialLinear 0
        (D.L.correction (fun x=>a • D.H T k x+D.H T l x)
          (fun x=>a*D.M T k x+D.M T l x) q) j =
        a*packedMaterialLinear 0 (A k) j+packedMaterialLinear 0 (A l) j := by
      have E := (D.valid.original_native_material_and_axial_increment_linear
        (D.H T k) (D.H T l) (D.M T k) (D.M T l)
        (fun x _=>D.Hsmooth T k x) (fun x _=>D.Hsmooth T l x)
        (D.Msmooth T k).contDiffOn (D.Msmooth T l).contDiffOn
        (fun _=>1) (fun _=>1) ((LinearMap.proj j).comp (packedMaterialLinear 0)).toContinuousLinearMap
        0 (D.xCoeff j) (D.axialCoeff 0) a q hq).1
      simp only [one_smul] at E
      exact E
    have E : packedMaterialLinear 0
        (D.L.correction (fun x=>a • D.H T k x+D.H T l x)
          (fun x=>a*D.M T k x+D.M T l x) q) =
        packedMaterialLinear 0 (a • A k+A l) := by
      rw [map_add,map_smul]
      exact funext P
    refine ⟨?_,?_⟩
    · exact (original_unpack_packed_material_tangent 0 _).symm.trans
        ((congrArg (unpackMaterialTangent 0) E).trans (original_unpack_packed_material_tangent 0 _))
    · funext j
      have R := (D.valid.original_native_material_and_axial_increment_linear
        (D.H T k) (D.H T l) (D.M T k) (D.M T l)
        (fun x _=>D.Hsmooth T k x) (fun x _=>D.Hsmooth T l x)
        (D.Msmooth T k).contDiffOn (D.Msmooth T l).contDiffOn
        (fun _=>1) (fun _=>1) ((LinearMap.proj (Sum.inl 0 : HamiltonCoord)).comp
          (packedMaterialLinear 0)).toContinuousLinearMap j (D.xCoeff _) (D.axialCoeff j) a q hq).2
      simp only [one_mul] at R
      change D.L.shift (fun x=>a • D.H T k x+D.H T l x)
        (fun x=>a*D.M T k x+D.M T l x) q j =
          a*D.L.shift (D.H T k) (D.M T k) q j+D.L.shift (D.H T l) (D.M T l) q j
      exact R
  · simp [W,ξ,extendCorrectionByZero,hq]

theorem nativeZero (D : ValidPackedDonor) (T : PhysicalTarget F) (q : MovingInput) :
    D.W T 0 q=0 ∧ D.ξ T 0 q=0 := by
  classical
  by_cases hq : q∈D.region
  · obtain ⟨E₁,E₂⟩ := original_prepared_donor_zero T D.Φ D.L.d D.dual D.wgt
    have Z := D.valid.zero_supported_correction hq (h:=D.H T 0) (m:=D.M T 0)
      (by rw [H,E₁]) (by rw [M,E₂])
    simpa only [W,ξ,extendCorrectionByZero,hq,ite_true] using ⟨Z.1.eq_of_nhds,Z.2.eq_of_nhds⟩
  · simp [W,ξ,extendCorrectionByZero,hq]

theorem properties (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) :
    ContDiff ℝ ∞ (D.raw T k) ∧
    (∀ x j,D.raw T k (x+torusLattice j)=D.raw T k x) ∧
    (∀ x j,x-latticeVector j∈closedBall D.center (D.radius+D.slack) →
      D.raw T k x=packedNativeDonorLocal D.Ψ (D.W T k) (D.ξ T k) (x-latticeVector j)) ∧
    (∀ x,x∉translates D.center (D.radius+D.slack) → D.raw T k x=0) := by
  classical
  exact original_Hamilton_localized_donor_piece_is_smooth_periodic D.valid D.Ψ D.Φ D.left D.right
    D.smoothΨ D.smoothΦ.continuous D.dual D.θ D.wgt D.projection
    (actualNativeElevenMetric T k) (actualNativeElevenMark T k) D.inside
    (fun q _=>D.Hsmooth T k q) (fun q _=>(D.Msmooth T k).contDiffAt)
    D.center D.radius D.slack D.slackNonneg D.support D.moved D.small

theorem rawCombine (D : ValidPackedDonor) (T : PhysicalTarget F) (a : ℝ) (k l : F) :
    D.raw T (a • k+l)=a • D.raw T k+D.raw T l := by
  funext q
  change D.raw T (a • k+l) q=a • D.raw T k q+D.raw T l q
  by_cases E : q∈translates D.center (D.radius+D.slack)
  · obtain ⟨j,hj⟩ := E
    rw [(D.properties T (a • k+l)).2.2.1 q j hj,(D.properties T k).2.2.1 q j hj,
      (D.properties T l).2.2.1 q j hj]
    let x := q-latticeVector j
    have C := (D.nativeCombine T a k l (hNormalizedSite x)).1
    have A := (D.nativeCombine T a k l (hNormalizedSite (D.Ψ x))).2
    change packedInteriorLinear x (D.W T (a • k+l) (hNormalizedSite x),
      D.ξ T (a • k+l) (hNormalizedSite (D.Ψ x))) =
        a • packedInteriorLinear x (D.W T k (hNormalizedSite x),D.ξ T k (hNormalizedSite (D.Ψ x)))+
        packedInteriorLinear x (D.W T l (hNormalizedSite x),D.ξ T l (hNormalizedSite (D.Ψ x)))
    rw [C,A]
    change packedInteriorLinear x
      (a • (D.W T k (hNormalizedSite x),D.ξ T k (hNormalizedSite (D.Ψ x)))+
        (D.W T l (hNormalizedSite x),D.ξ T l (hNormalizedSite (D.Ψ x)))) = _
    rw [map_add,map_smul]
  · simp only [(D.properties T (a • k+l)).2.2.2 q E,(D.properties T k).2.2.2 q E,
      (D.properties T l).2.2.2 q E,smul_zero,add_zero]

theorem rawZero (D : ValidPackedDonor) (T : PhysicalTarget F) : D.raw T 0=0 := by
  funext q
  by_cases E : q∈translates D.center (D.radius+D.slack)
  · obtain ⟨j,hj⟩ := E
    rw [(D.properties T 0).2.2.1 q j hj]
    let x := q-latticeVector j
    change packedInteriorLinear x (D.W T 0 (hNormalizedSite x),
      D.ξ T 0 (hNormalizedSite (D.Ψ x)))=0
    rw [(D.nativeZero T _).1,(D.nativeZero T _).2]
    exact map_zero (packedInteriorLinear x)
  · exact (D.properties T 0).2.2.2 q E

def rawLinear (D : ValidPackedDonor) (T : PhysicalTarget F) :
    F→ₗ[ℝ](TorusCover→PackedSectionSlot→ℝ) where
  toFun := D.raw T
  map_add' k l := by simpa only [one_smul] using D.rawCombine T 1 k l
  map_smul' a k := by simpa only [add_zero,D.rawZero T,RingHom.id_apply] using D.rawCombine T a k 0

/-- Exact linear map into the same actual periodic carrier, for this
source-chart current state and fixed existing target weight. -/
def correction (D : ValidPackedDonor) (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F) :
    F→ₗ[ℝ]E :=
  S.packLinear (D.rawLinear T) (fun k=>(D.properties T k).1) (fun k=>(D.properties T k).2.1)

theorem original_actual_packed_donor_correction (D : ValidPackedDonor)
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F) (k : F) :
    S.read (D.correction S T k)=periodizedNativeDonor D.Ψ (D.W T k) (D.ξ T k) := by
  exact S.read_packLinear _ _ _ k

#print axioms nativeCombine
#print axioms original_actual_packed_donor_correction
end ValidPackedDonor
end SAQG.Sections.Gravity.Hamilton09

