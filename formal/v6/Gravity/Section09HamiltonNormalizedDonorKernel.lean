import Gravity.Section09HamiltonNormalizedNativeJet
import Gravity.Section09HamiltonFixedBaseKernel
import Gravity.Section09HamiltonPeriodicRightReadback

/-! The operator on a native chart representative is read from the
periodic displacement jet, plus the fixed physical reference evaluated
at the site. Neither the raw angular position nor the reference profile
is silently treated as a periodic state channel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask

def hDecodeLinear : (HamiltonCoord→ℝ)→ₗ[ℝ]MovingInput where
  toFun := hDecode
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rawUnpackLinear : (RawNativeDonorRow→ℝ)→ₗ[ℝ](MovingInput×(Fin 4→ℝ)) where
  toFun v := (hDecode (fun j=>v (.inl j)),fun j=>v (.inr j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def packedNativeOutputRouting (x : TorusCover) :
    (RawNativeDonorRow→ℝ)→L[ℝ](PackedSectionSlot→ℝ) :=
  ((packedInteriorLinear x).comp rawUnpackLinear).toContinuousLinearMap

theorem packedNativeOutputRouting_smooth : ContDiff ℝ ∞ packedNativeOutputRouting := by
  classical
  let bid (i : RawNativeDonorRow) := rawUnpackLinear (Pi.single i (1:ℝ))
  have sm (i : RawNativeDonorRow) : ContDiff ℝ ∞ (fun x=>packedInteriorLinear x (bid i)) :=
    original_packed_native_donor_local_smooth id (fun _=>(bid i).1) (fun _=>(bid i).2)
      contDiff_id contDiff_const contDiff_const
  have eq : packedNativeOutputRouting =
      fun x=>∑ i,(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : RawNativeDonorRow=>ℝ) i).smulRight
        (packedInteriorLinear x (bid i)) := by
    funext x
    apply DFunLike.ext
    intro v
    have V : (∑ i : RawNativeDonorRow,v i • Pi.single i (1:ℝ)) = v := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    have E := congrArg (packedNativeOutputRouting x) V
    simp only [map_sum,map_smul] at E
    let f := fun i : RawNativeDonorRow=>(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : RawNativeDonorRow=>ℝ) i).smulRight
      (packedInteriorLinear x (bid i))
    have Vsum (t : Finset RawNativeDonorRow) : (∑ i∈t,f i) v=∑ i∈t,f i v := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hi IH =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi]
        change f i v+(∑ j∈t,f j) v=_
        rw [IH]
    rw [Vsum Finset.univ]
    exact E.symm
  rw [eq]
  exact ContDiff.sum (fun i _=>
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (RawNativeDonorRow→ℝ) (PackedSectionSlot→ℝ)
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : RawNativeDonorRow=>ℝ) i)).contDiff.comp (sm i))

structure FixedDonorChartReference where
  base : TorusCover→MovingInput
  normals : TorusCover→CorrectionBackgroundProfile
  sites : Set TorusCover
  isOpen_sites : IsOpen sites
  baseSmooth : ContDiffOn ℝ ∞ base sites
  normalsSmooth : ContDiffOn ℝ ∞ normals sites

namespace FixedDonorChartReference
abbrev LocalInput := TorusCover×(HamiltonCoord→ℝ)
abbrev StateJet (r : ℕ) := CorrectionJet (HamiltonCoord→ℝ) r

def chartDomain (B : FixedDonorChartReference) : Set LocalInput := Prod.fst ⁻¹' B.sites

theorem chartDomain_open (B : FixedDonorChartReference) : IsOpen B.chartDomain :=
  B.isOpen_sites.preimage continuous_fst

def rawChart (B : FixedDonorChartReference) (v : LocalInput) : OriginalCorrectionOutputState :=
  (rebuildFixedBaseCorrectionProfile
    (packedMaterialAngle v.1,B.base v.1,hDecode v.2,B.normals v.1),(0,(0,(1,1))))

theorem rawChart_smooth (B : FixedDonorChartReference) :
    ContDiffOn ℝ ∞ B.rawChart B.chartDomain := by
  have angle : ContDiff ℝ ∞ packedMaterialAngle :=
    (contDiff_apply ℝ (fun _ : Fin 4=>ℝ) 3).mul contDiff_const
  have first : MapsTo (Prod.fst : LocalInput→TorusCover) B.chartDomain B.sites :=
    fun _ h=>h
  exact (original_fixed_base_correction_profile_smooth.comp_contDiffOn
    ((angle.contDiffOn.comp contDiffOn_fst first).prodMk
      ((B.baseSmooth.comp contDiffOn_fst first).prodMk
        ((hDecodeLinear.toContinuousLinearMap.contDiff.comp contDiff_snd).contDiffOn.prodMk
          (B.normalsSmooth.comp contDiffOn_fst first))))).prodMk contDiffOn_const

def addSiteJet (r : ℕ) (z : StateJet r×TorusCover) : CorrectionJet LocalInput r :=
  fun j=>(actualCorrectionDirectionalJet coverAxis r id z.2 j,z.1 j)

theorem addSiteJet_smooth (r : ℕ) : ContDiff ℝ ∞ (addSiteJet r) := by
  have Y := contDiffOn_univ.mp
    (original_actual_directional_jet_smooth coverAxis (id : TorusCover→TorusCover) r
      isOpen_univ contDiff_id.contDiffOn)
  apply contDiff_pi.mpr
  intro j
  let P := contDiff_apply (n:=∞) ℝ (fun _ : Fin r→Fin 5=>TorusCover) j
  let Q := contDiff_apply (n:=∞) ℝ (fun _ : Fin r→Fin 5=>HamiltonCoord→ℝ) j
  exact (P.comp (Y.comp contDiff_snd)).prodMk (Q.comp contDiff_fst)

theorem original_add_site_jet_exact (r : ℕ) (w : TorusCover→HamiltonCoord→ℝ)
    {U : Set TorusCover} (o : IsOpen U) (sw : ContDiffOn ℝ ∞ w U) (x : TorusCover) (hx : x∈U) :
    addSiteJet r (actualCorrectionDirectionalJet coverAxis r w x,x)=
      actualCorrectionDirectionalJet coverAxis r (fun y=>(y,w y)) x := by
  have E := original_actual_background_profile_is_same_jet coverAxis id w r o contDiff_id.contDiffOn sw hx
  funext j
  exact Prod.ext (congrFun E.1 j).symm (congrFun E.2 j).symm

def chartJet (B : FixedDonorChartReference) (r : ℕ) (z : StateJet r×TorusCover) :
    CorrectionJet OriginalCorrectionOutputState r :=
  normalizeActualJet r (correctionNativeChartJet B.rawChart r (addSiteJet r z))

def jetOpen (B : FixedDonorChartReference) (r : ℕ) : Set (StateJet r×TorusCover) :=
  addSiteJet r ⁻¹' correctionNativeChartJetDomain B.chartDomain r

theorem jetOpen_open (B : FixedDonorChartReference) (r : ℕ) : IsOpen (B.jetOpen r) :=
  (original_native_chart_jet_domain_open _ B.chartDomain_open r).preimage (addSiteJet_smooth r).continuous

theorem chartJet_smooth (B : FixedDonorChartReference) (r : ℕ) :
    ContDiffOn ℝ ∞ (B.chartJet r) (B.jetOpen r) :=
  ((normalizeActualJet r : CorrectionJet OriginalCorrectionOutputState r→L[ℝ]
      CorrectionJet OriginalCorrectionOutputState r).contDiff).comp_contDiffOn
    ((original_native_chart_jet_smooth B.rawChart B.chartDomain_open B.rawChart_smooth r).comp
      ((addSiteJet_smooth r).contDiffOn : ContDiffOn ℝ ∞ (addSiteJet r) (B.jetOpen r))
      (fun _ h=>h))

variable {p : ChartParameters}
def packedKernelDomain (B : FixedDonorChartReference) (C : PhysicalDonorKernelCharts p) :
    Set (StateJet C.order×TorusCover) :=
  B.jetOpen C.order ∩ B.chartJet C.order ⁻¹' C.jointDomain

theorem packedKernelDomain_open (B : FixedDonorChartReference) (C : PhysicalDonorKernelCharts p) :
    IsOpen (B.packedKernelDomain C) :=
  (B.chartJet_smooth C.order).continuousOn.isOpen_inter_preimage
    (B.jetOpen_open C.order) C.jointDomain_open

def packedKernelAt (B : FixedDonorChartReference) {r : ℕ}
    (R : CorrectionJet OriginalCorrectionOutputState r→NativePreparedJet r→L[ℝ](RawNativeDonorRow→ℝ))
    (z : StateJet r×TorusCover) : NativePreparedJet r→L[ℝ](PackedSectionSlot→ℝ) where
  toFun f := packedNativeOutputRouting z.2 (R (B.chartJet r z) (normalizeActualJet r f))
  map_add' a b := by simp only [map_add]
  map_smul' c a := by simp only [map_smul,RingHom.id_apply]
  cont := (packedNativeOutputRouting z.2).continuous.comp
    ((R (B.chartJet r z)).continuous.comp (normalizeActualJet r).continuous)

theorem packedKernelAt_apply (B : FixedDonorChartReference) {r : ℕ}
    (R : CorrectionJet OriginalCorrectionOutputState r→NativePreparedJet r→L[ℝ](RawNativeDonorRow→ℝ))
    (z : StateJet r×TorusCover) (f : NativePreparedJet r) :
    B.packedKernelAt R z f =
      packedNativeOutputRouting z.2 (R (B.chartJet r z) (normalizeActualJet r f)) := rfl

def packedKernel (B : FixedDonorChartReference) (C : PhysicalDonorKernelCharts p)
    (z : StateJet C.order×TorusCover) : NativePreparedJet C.order→L[ℝ](PackedSectionSlot→ℝ) :=
  B.packedKernelAt C.rawJointRead z

theorem original_symbolic_packed_kernel_smooth (B : FixedDonorChartReference) {r : ℕ}
    (R : CorrectionJet OriginalCorrectionOutputState r→NativePreparedJet r→L[ℝ](RawNativeDonorRow→ℝ))
    (V : Set (CorrectionJet OriginalCorrectionOutputState r))
    (sR : ContDiffOn ℝ ∞ R V) :
    ContDiffOn ℝ ∞ (B.packedKernelAt R) (B.jetOpen r ∩ B.chartJet r ⁻¹' V) := by
  have H : ContDiffOn ℝ ∞
      (fun z : StateJet r×TorusCover=>(packedNativeOutputRouting z.2).comp
        ((R (B.chartJet r z)).comp (normalizeActualJet r)))
      (B.jetOpen r ∩ B.chartJet r ⁻¹' V) :=
    (packedNativeOutputRouting_smooth.comp contDiff_snd).contDiffOn.clm_comp
      ((sR.comp ((B.chartJet_smooth r).mono inter_subset_left)
        (fun _ hz=>hz.2)).clm_comp contDiffOn_const)
  apply H.congr
  intro z hz
  apply DFunLike.ext
  intro f
  rw [packedKernelAt_apply]
  simp only [ContinuousLinearMap.comp_apply]

theorem original_packed_native_joint_kernel_smooth (B : FixedDonorChartReference)
    (C : PhysicalDonorKernelCharts p) :
    ContDiffOn ℝ ∞ (B.packedKernel C) (B.packedKernelDomain C) :=
  B.original_symbolic_packed_kernel_smooth C.rawJointRead C.jointDomain C.rawJointRead_smooth

end FixedDonorChartReference

#print axioms FixedDonorChartReference.original_add_site_jet_exact
#print axioms packedNativeOutputRouting_smooth
#print axioms FixedDonorChartReference.original_packed_native_joint_kernel_smooth
end SAQG.Sections.Gravity.Hamilton09

