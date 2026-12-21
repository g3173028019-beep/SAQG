import Gravity.Section27ActualCompactCovectorAtlas
import Gravity.Section27ActualWeightedTraceBound
import Gravity.Section27ActualCompactRefinement

/-! §27 new replay candidate: an actual smooth native pullback and its
two native covector components on the accepted nested box. No global
C¹ extension is assumed. Independently re-derived after the reset. -/
noncomputable section
set_option autoImplicit false
open Set Topology Filter MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen.NativeBoxLocal
open CoverPoincare

local instance nativeBoxLocalMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance nativeBoxLocalBorel : BorelSpace FourCoreScreen := ⟨rfl⟩
local instance nativeBoxLocalCompact : CompactSpace FourCoreScreen :=
  actual_four_core_screen_compact

def nativeBoxClamp (z : ℝ×ℝ) (r : ℝ) (q : ℝ×ℝ) : ℝ×ℝ :=
  (max (z.1-r) (min (z.1+r) q.1),max (z.2-r) (min (z.2+r) q.2))

theorem native_box_clamp_continuous (z : ℝ×ℝ) (r : ℝ) :
    Continuous (nativeBoxClamp z r) := by
  exact (continuous_const.max (continuous_const.min continuous_fst)).prodMk
    (continuous_const.max (continuous_const.min continuous_snd))

theorem native_box_clamp_lands (z : ℝ×ℝ) (r : ℝ) (hr : 0≤r) (q : ℝ×ℝ) :
    nativeBoxClamp z r q∈nativeClosedBox z r := by
  have hb (a : ℝ) : a-r≤a+r := (sub_le_self a hr).trans (le_add_of_nonneg_right hr)
  exact ⟨⟨le_max_left _ _,max_le (hb _) (min_le_left _ _)⟩,
    ⟨le_max_left _ _,max_le (hb _) (min_le_left _ _)⟩⟩

theorem native_box_clamp_exact {z : ℝ×ℝ} {r : ℝ} {q : ℝ×ℝ}
    (hq : q∈nativeClosedBox z r) : nativeBoxClamp z r q=q := by
  unfold nativeBoxClamp
  exact Prod.ext (by rw [min_eq_right hq.1.2,max_eq_right hq.1.1])
    (by rw [min_eq_right hq.2.2,max_eq_right hq.2.1])

theorem native_energy_closed_inside_outer (z : ℝ×ℝ) (r : ℝ) (hr : 0<r) :
    nativeClosedBox z (2*r)⊆nativeOpenBox z (3*r) := by
  have hr23 : 2*r<3*r := mul_lt_mul_of_pos_right (by norm_num) hr
  rintro q ⟨hx,hy⟩
  exact ⟨⟨(sub_lt_sub_left hr23 z.1).trans_le hx.1,
    hx.2.trans_lt (add_lt_add_right hr23 z.1)⟩,
    ⟨(sub_lt_sub_left hr23 z.2).trans_le hy.1,
    hy.2.trans_lt (add_lt_add_right hr23 z.2)⟩⟩

theorem native_energy_box_subset_closed (z : ℝ×ℝ) (r : ℝ) :
    nativeEnergyBox z r⊆nativeClosedBox z r :=
  prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

theorem native_box_inner_native {p : FourCoreScreen} (W : ActualNativeBoxAt p) :
    nativeClosedBox (W.native.coord p) (2*W.radius)⊆actualScalarChartDomain W.native.chart := by
  intro q hq
  have h : q∈nativeOpenBox (W.native.coord p) (3*W.radius) :=
    native_energy_closed_inside_outer (W.native.coord p) W.radius W.radiusPos hq
  apply W.ambientClosedBox
  exact ⟨⟨h.1.1.le,h.1.2.le⟩,⟨h.2.1.le,h.2.2.le⟩⟩

theorem actual_box_derivative_extensions {p : FourCoreScreen} (W : ActualNativeBoxAt p)
    (u : actualSmoothHeightL2Core) :
    let z := W.native.coord p
    let r := W.radius
    let h := actualScalarPullback W.native.chart (actualSmoothRepresentative u)
    ∃ f X Y : (ℝ×ℝ)→ℝ, Continuous f ∧ Continuous X ∧ Continuous Y ∧
      (∀ q∈nativeClosedBox z (2*r),
        f q=h q ∧ X q=actualNativeCovector W.native.chart u q (1,0) ∧
          Y q=actualNativeCovector W.native.chart u q (0,1)) ∧
      ∀ q∈nativeClosedBox z (2*r),
        HasDerivAt (fun a=>f (a,q.2)) (X q) q.1 ∧
        HasDerivAt (fun b=>f (q.1,b)) (Y q) q.2 ∧
        HasDerivAt (fun a=>h (a,q.2)) (X q) q.1 ∧
        HasDerivAt (fun b=>h (q.1,b)) (Y q) q.2 := by
  dsimp only
  let z := W.native.coord p
  let r := W.radius
  let j := W.native.chart
  let h := actualScalarPullback j (actualSmoothRepresentative u)
  let C := nativeBoxClamp z (3*r)
  let f := h ∘ C
  let X := fun q=>actualNativeCovector j u (C q) (1,0)
  let Y := fun q=>actualNativeCovector j u (C q) (0,1)
  have hC : Continuous C := native_box_clamp_continuous _ _
  have hr : 0≤3*r := mul_nonneg (by norm_num) W.radiusPos.le
  have hm (q : ℝ×ℝ) : C q∈actualScalarChartDomain j :=
    W.ambientClosedBox (native_box_clamp_lands z (3*r) hr q)
  have hh := (actual_smooth_representative_native u) j
  have hd := actual_native_covector_continuousOn j u
  have hx := (hd.clm_apply (continuousOn_const (c:=((1,0):ℝ×ℝ)))).comp_continuous hC hm
  have hy := (hd.clm_apply (continuousOn_const (c:=((0,1):ℝ×ℝ)))).comp_continuous hC hm
  have hInner := native_energy_closed_inside_outer z r W.radiusPos
  have hcc (q) (hq : q∈nativeOpenBox z (3*r)) : C q=q :=
    native_box_clamp_exact (r:=3*r) (z:=z)
      ⟨⟨hq.1.1.le,hq.1.2.le⟩,⟨hq.2.1.le,hq.2.2.le⟩⟩
  refine ⟨f,X,Y,hh.continuousOn.comp_continuous hC hm,hx,hy,?_,?_⟩
  · intro q hq
    have eq := hcc q (hInner hq)
    exact ⟨congrArg h eq,congrArg (fun w=>actualNativeCovector j u w (1,0)) eq,
      congrArg (fun w=>actualNativeCovector j u w (0,1)) eq⟩
  · intro q hq
    have hqD := native_box_inner_native W hq
    have hqO := hInner hq
    have heC := hcc q hqO
    have hf' : HasFDerivAt h (actualNativeCovector j u q) q :=
      ((hh.differentiableOn (by simp) q hqD).differentiableAt
        ((actual_scalar_chart_domain_open j).mem_nhds hqD)).hasFDerivAt
    have hxφ : HasDerivAt (fun a : ℝ => (a,q.2)) (1,0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hyφ : HasDerivAt (fun b : ℝ => (q.1,b)) (0,1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have hdx : HasDerivAt (fun a=>h (a,q.2)) (X q) q.1 := by
      simpa only [X,heC] using! hf'.comp_hasDerivAt q.1 hxφ
    have hdy : HasDerivAt (fun b=>h (q.1,b)) (Y q) q.2 := by
      simpa only [Y,heC] using! hf'.comp_hasDerivAt q.2 hyφ
    have hO : IsOpen (nativeOpenBox z (3*r)) := isOpen_Ioo.prod isOpen_Ioo
    refine ⟨hdx.congr_of_eventuallyEq ?_,hdy.congr_of_eventuallyEq ?_,hdx,hdy⟩
    · filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hO.mem_nhds hqO)] with a ha
      exact congrArg h (hcc (a,q.2) ha)
    · filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hO.mem_nhds hqO)] with b hb
      exact congrArg h (hcc (q.1,b) hb)

theorem actual_native_box_variance_patch_le_energy {p : FourCoreScreen} (W : ActualNativeBoxAt p)
    (u : actualSmoothHeightL2Core) (m : ℝ) :
    varianceAbout actualFourCoreQuietArea W.testRegion (actualSmoothRepresentative u) m ≤
      ∫ x in W.energyRegion, (actualSmoothRepresentative u x-m)^2 ∂actualFourCoreQuietArea := by
  have hf : Continuous (fun x=>(actualSmoothRepresentative u x-m)^2) :=
    ((actualSmoothRepresentative u).continuous.sub continuous_const).pow 2
  have hi : Integrable (fun x=>(actualSmoothRepresentative u x-m)^2) actualFourCoreQuietArea :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact setIntegral_mono_set hi.integrableOn (ae_of_all _ (fun _=>sq_nonneg _))
    (Filter.Eventually.of_forall ((actual_native_box_nested W).1 : W.testRegion⊆W.energyRegion))

theorem actual_single_box_quadratic_with_native_extensions {p : FourCoreScreen}
    (W : ActualNativeBoxAt p) (u : actualSmoothHeightL2Core) (X Y : (ℝ×ℝ)→ℝ)
    (hEq : ∀ q∈nativeClosedBox (W.native.coord p) (2*W.radius),
      X q=actualNativeCovector W.native.chart u q (1,0) ∧
        Y q=actualNativeCovector W.native.chart u q (0,1)) {x : FourCoreScreen}
    (hx : x∈W.energyRegion) :
    let z := W.native.coord x
    let T := actualNativeInverseTriple W.native.chart z
    dirichletQuad T.1 T.2.1 T.2.2 (X z) (Y z)=actualSinglePatchQuadratic W.tracePatch u x := by
  have ht := (actual_native_box_nested W).2 hx
  have hZ := native_energy_box_subset_closed _ _ hx.2
  have hh := hEq _ hZ
  simp only [actualSinglePatchQuadratic,actualTraceA,actualTraceB,actualTraceC,
    actualRestrictedCoordinateScalar,actualRestrictedCovector,indicator_of_mem ht,
    Function.comp_apply]
  change dirichletQuad _ _ _ (X _) (Y _) =
    dirichletQuad _ _ _ (actualNativeCovector W.native.chart u (W.native.coord x) (1,0))
      (actualNativeCovector W.native.chart u (W.native.coord x) (0,1))
  rw [hh.1,hh.2]
  rfl

#print axioms actual_box_derivative_extensions
#print axioms actual_single_box_quadratic_with_native_extensions
#print axioms actual_native_box_variance_patch_le_energy
end SAQG.Full.Gravity.ProductScreen.NativeBoxLocal
