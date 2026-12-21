import Gravity.Section27ActualHeightEmbedding
import Gravity.Section27WeldAnnulusChart
import Gravity.Section27QuietEdgeChart
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Concrete scalar core for the original resolved §27 specimen. A
height is a *single* continuous screen function, smooth in the actual
native cap, exterior sheet, exterior signed edge and crossing-weld
pullbacks. The L² image is its faithful linear image on actual quiet
area. This is a simultaneous chart-condition core, not a new global
smooth-manifold structure or an independent gradient representation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory Topology
open SAQG.Full.Gravity.ProductScreen.LocalPoincare SAQG.Full.Gravity.ProductScreen.EdgeChart
namespace SAQG.Full.Gravity.ProductScreen

local instance nativeScalarMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance nativeScalarBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

inductive ActualScalarChart
  | cap (corner : Bool×Bool)
  | flat (sheet : Bool)
  | edge (axis side : Bool)
  | weld (corner : Bool×Bool)

/-- Actual coordinate parameter sets, restricted to their native
validity. The flat and signed-edge portions use the actual exterior,
while each weld domain crosses the corresponding circular cutoff. -/
def actualScalarChartDomain : ActualScalarChart→Set (ℝ×ℝ)
  | .cap _ => {q | cornerRad q<4}
  | .flat s => strictFlatBox ∩ concreteFlatSheet s ⁻¹' quietExterior
  | .edge k s => safeEdgeDomain k s
  | .weld _ => OldWeldAnnulus

theorem actual_scalar_chart_domain_open (j : ActualScalarChart) :
    IsOpen (actualScalarChartDomain j) := by
  cases j with
  | cap v =>
    have hc : Continuous cornerRad := by unfold cornerRad cornerNormSq; fun_prop
    exact isOpen_lt hc continuous_const
  | flat s =>
    exact (isOpen_Ioo.prod isOpen_Ioo).inter
      (quietExterior_open.preimage (actual_concrete_flat_sheet_continuous s))
  | edge k s => exact safeEdgeDomain_open k s
  | weld v => exact actual_old_weld_annulus_is_open

/-- On the weld parameter set use the actual inverse of its verified
homeomorphism. The total extension outside that open set is used only
to express `ContDiffOn` and adds no restriction. -/
def actualScalarChartToScreen (j : ActualScalarChart) : (ℝ×ℝ)→FourCoreScreen := by
  classical
  exact match j with
  | .cap v => capCartesianToScreen v
  | .flat s => concreteFlatSheet s
  | .edge k s => edgeIntoQuiet k s
  | .weld v => fun q=>if h : q∈OldWeldAnnulus then
      ((actual_weld_annulus_chart v).symm ⟨q,h⟩).val
    else capCartesianToScreen v (0,0)

theorem actual_scalar_weld_native_inverse (v : Bool×Bool) (q : OldWeldAnnulus) :
    actualScalarChartToScreen (.weld v) q.val=((actual_weld_annulus_chart v).symm q).val := by
  simp [actualScalarChartToScreen,q.property]

def actualScalarPullback (j : ActualScalarChart) (H : ActualContinuousHeight) : (ℝ×ℝ)→ℝ :=
  fun q=>H (actualScalarChartToScreen j q)

def ActualNativeSmooth (H : ActualContinuousHeight) : Prop :=
  ∀ j,ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (actualScalarPullback j H) (actualScalarChartDomain j)

def actualNativeSmoothHeights : Submodule ℝ ActualContinuousHeight where
  carrier := {H | ActualNativeSmooth H}
  zero_mem' := by
    intro j
    exact contDiffOn_const
  add_mem' := by
    intro H K hH hK j
    exact (hH j).add (hK j)
  smul_mem' := by
    intro r H hH j
    exact (hH j).const_smul r

/-- The shared scalar test core, inside precisely the weak-energy
module's already existing HeightL2. -/
def actualSmoothHeightL2Core : Submodule ℝ (WeakEnergy.HeightL2 actualFourCoreQuietArea) :=
  actualNativeSmoothHeights.map actualHeightEmbedding.toLinearMap

theorem actual_smooth_height_l2_core_unique_representative
    (z : WeakEnergy.HeightL2 actualFourCoreQuietArea) (hz : z∈actualSmoothHeightL2Core) :
    ∃! H : ActualContinuousHeight,ActualNativeSmooth H ∧ actualHeightEmbedding H=z := by
  obtain ⟨H,hH,h⟩ := hz
  exact ⟨H,⟨hH,h⟩,fun K hK=>actual_height_embedding_injective (hK.2.trans h.symm)⟩

theorem actual_smooth_height_l2_core_constants (r : ℝ) :
    actualHeightEmbedding (ContinuousMap.const FourCoreScreen r)∈actualSmoothHeightL2Core := by
  exact ⟨ContinuousMap.const FourCoreScreen r,(fun _=>contDiffOn_const),rfl⟩

theorem actual_smooth_height_l2_core_contains_one_nonzero :
    ∃ z∈actualSmoothHeightL2Core,z≠0 := by
  let H : ActualContinuousHeight := ContinuousMap.const FourCoreScreen 1
  refine ⟨actualHeightEmbedding H,actual_smooth_height_l2_core_constants 1,?_⟩
  intro h
  have H0 : H=0 := actual_height_embedding_injective (h.trans actualHeightEmbedding.map_zero.symm)
  have E := congrArg (fun f : ActualContinuousHeight=>f (capCartesianToScreen (false,false) (0,0))) H0
  change (1:ℝ)=0 at E
  exact one_ne_zero E

/-- Any two smooth representatives of an L² height have the same actual
chart restrictions and Fréchet derivatives. There is still no choice
of gradient target space or claim of global compatibility of covectors. -/
theorem actual_native_pullback_fderiv_independent_of_height_rep
    (H K : ActualContinuousHeight)
    (h : actualHeightEmbedding H=actualHeightEmbedding K) (j : ActualScalarChart) (q : ℝ×ℝ) :
    fderiv ℝ (actualScalarPullback j H) q=fderiv ℝ (actualScalarPullback j K) q := by
  have E := actual_equal_height_native_pullback h (actualScalarChartToScreen j)
  exact congrArg (fun f : (ℝ×ℝ)→ℝ=>fderiv ℝ f q) E

#print axioms actual_scalar_chart_domain_open
#print axioms actual_scalar_weld_native_inverse
#print axioms actual_smooth_height_l2_core_unique_representative
#print axioms actual_smooth_height_l2_core_constants
#print axioms actual_smooth_height_l2_core_contains_one_nonzero
#print axioms actual_native_pullback_fderiv_independent_of_height_rep
end SAQG.Full.Gravity.ProductScreen
end
