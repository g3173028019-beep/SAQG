import Gravity.Section27ActualTraceCoefficients
import Gravity.Section27ActualFlatWeldCovector

/-! Exact differential transition on both strictly signed halves of
the original two-sheet flat unfolded edge. The true slit coordinate
glues the native charts with an orthogonal signed permutation; the
mathematical edge point itself is excluded from sheet coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter Topology
namespace SAQG.Full.Gravity.ProductScreen
open LocalPoincare EdgeChart

def actualEdgeNativeDerivative (axis side sheet : Bool) : (ℝ×ℝ)→L[ℝ](ℝ×ℝ) :=
  let f := ContinuousLinearMap.fst ℝ ℝ ℝ
  let g := sheetSign side • -(sheetSign sheet • ContinuousLinearMap.snd ℝ ℝ ℝ)
  if axis then g.prod f else f.prod g

theorem actual_edge_native_hasFDerivAt (axis side sheet : Bool) (z : ℝ×ℝ) :
    HasFDerivAt (edgeNative axis side sheet) (actualEdgeNativeDerivative axis side sheet) z := by
  have hX : HasFDerivAt (Prod.fst : ℝ×ℝ→ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have hY : HasFDerivAt (Prod.snd : ℝ×ℝ→ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have h0 := ((hY.const_mul (sheetSign sheet)).const_sub 8).const_mul (sheetSign side)
  have hg : HasFDerivAt (fun z : ℝ×ℝ=>sheetSign side*(8-sheetSign sheet*z.2))
      (sheetSign side • -(sheetSign sheet • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := h0
  cases axis
  · exact hX.prodMk hg
  · exact hg.prodMk hX

theorem actual_edge_half_native_strict_box (axis side sheet : Bool)
    (z : ℝ×ℝ) (hD : z∈physicalEdgeDiamond) (hs : 0<sheetSign sheet*z.2) :
    edgeNative axis side sheet z∈strictFlatBox := by
  have hD' : abs z.1+abs z.2<8 := hD
  have h₁ : z.1∈Ioo (-8:ℝ) 8 := abs_lt.mp (by linarith only [hD',abs_nonneg z.2])
  have h₂ : -8<z.2 ∧ z.2<8 := abs_lt.mp (by linarith only [hD',abs_nonneg z.1])
  have h₂' : sheetSign side*(8-sheetSign sheet*z.2)∈Ioo (-8:ℝ) 8 := by
    cases side <;> cases sheet <;> simp [sheetSign] at hs ⊢ <;> constructor <;> linarith only [hs,h₂.1,h₂.2]
  cases axis
  · exact ⟨h₁,h₂'⟩
  · exact ⟨h₂',h₁⟩

theorem actual_native_edge_flat_covector_chain (axis side sheet : Bool)
    (u : actualSmoothHeightL2Core) (z : ℝ×ℝ)
    (hD : z∈safeEdgeDomain axis side) (hs : 0<sheetSign sheet*z.2) :
    actualNativeCovector (.edge axis side) u z=
      (actualNativeCovector (.flat sheet) u (edgeNative axis side sheet z)).comp
        (actualEdgeNativeDerivative axis side sheet) := by
  let H := actualSmoothRepresentative u
  have hz : edgeNative axis side sheet z∈actualScalarChartDomain (.flat sheet) := by
    refine ⟨actual_edge_half_native_strict_box axis side sheet z hD.1 hs,?_⟩
    change concreteFlatSheet sheet (edgeNative axis side sheet z)∈quietExterior
    rw [←edgeIntoQuiet_on_half axis side sheet z hs.le]
    exact hD.2
  have hF := (actual_smooth_representative_native u (.flat sheet)).differentiableOn (by simp)
  have hD' := (hF _ hz).differentiableAt ((actual_scalar_chart_domain_open (.flat sheet)).mem_nhds hz)
  have hj := hD'.hasFDerivAt.comp z (actual_edge_native_hasFDerivAt axis side sheet z)
  have hg : actualScalarPullback (.edge axis side) H =ᶠ[𝓝 z]
      actualScalarPullback (.flat sheet) H ∘ edgeNative axis side sheet := by
    have ho : IsOpen {z : ℝ×ℝ | 0<sheetSign sheet*z.2} :=
      isOpen_lt continuous_const (continuous_snd.const_mul _)
    filter_upwards [ho.mem_nhds (show z∈{z : ℝ×ℝ | 0<sheetSign sheet*z.2} from hs)] with w hw
    change H (edgeIntoQuiet axis side w)=H (concreteFlatSheet sheet (edgeNative axis side sheet w))
    rw [edgeIntoQuiet_on_half axis side sheet w ((show 0<sheetSign sheet*w.2 from hw).le)]
  exact (hj.congr_of_eventuallyEq hg).fderiv

theorem actual_edge_flat_covector_energy (axis side sheet : Bool)
    (u : actualSmoothHeightL2Core) (z : ℝ×ℝ)
    (hD : z∈safeEdgeDomain axis side) (hs : 0<sheetSign sheet*z.2) :
    let p := actualNativeCovector (.edge axis side) u z
    let q := actualNativeCovector (.flat sheet) u (edgeNative axis side sheet z)
    flatDot (p capE₀,p capE₁) (p capE₀,p capE₁)=
      flatDot (q capE₀,q capE₁) (q capE₀,q capE₁) := by
  let q := actualNativeCovector (.flat sheet) u (edgeNative axis side sheet z)
  dsimp only
  rw [actual_native_edge_flat_covector_chain axis side sheet u z hD hs]
  change flatDot (q (actualEdgeNativeDerivative axis side sheet capE₀),
      q (actualEdgeNativeDerivative axis side sheet capE₁))
    (q (actualEdgeNativeDerivative axis side sheet capE₀),q (actualEdgeNativeDerivative axis side sheet capE₁)) =
      flatDot (q capE₀,q capE₁) (q capE₀,q capE₁)
  have h₀ : actualEdgeNativeDerivative axis side sheet capE₀=if axis then capE₁ else capE₀ := by
    cases axis <;> cases side <;> cases sheet <;> simp [actualEdgeNativeDerivative,capE₀,capE₁,sheetSign]
  have h₁ : actualEdgeNativeDerivative axis side sheet capE₁=
      (-(sheetSign side*sheetSign sheet)) • (if axis then capE₀ else capE₁) := by
    cases axis <;> cases side <;> cases sheet <;> simp [actualEdgeNativeDerivative,capE₀,capE₁,sheetSign]
  rw [h₀,h₁,map_smul]
  cases axis <;> cases side <;> cases sheet <;> simp [flatDot,sheetSign,smul_eq_mul] <;> ring

theorem actual_edge_weld_covector_energy (axis side sheet : Bool) (v : Bool×Bool)
    (u : actualSmoothHeightL2Core) (z : ℝ×ℝ)
    (hD : z∈safeEdgeDomain axis side) (hs : 0<sheetSign sheet*z.2)
    (hW : edgeIntoQuiet axis side z∈ActualWeldOpen v) :
    let p := actualNativeCovector (.edge axis side) u z
    let Z := concreteFlatToWeldOld v sheet (edgeNative axis side sheet z)
    let q := actualNativeCovector (.weld v) u Z
    let T := actualNativeInverseTriple (.weld v) Z
    flatDot (p capE₀,p capE₁) (p capE₀,p capE₁) =
      dirichletQuad T.1 T.2.1 T.2.2 (q capE₀) (q capE₁) := by
  have hsW : concreteFlatSheet sheet (edgeNative axis side sheet z)∈ActualWeldOpen v := by
    rwa [edgeIntoQuiet_on_half axis side sheet z hs.le] at hW
  exact (actual_edge_flat_covector_energy axis side sheet u z hD hs).trans
    (actual_flat_weld_covector_energy v sheet u (edgeNative axis side sheet z)
      (actual_edge_half_native_strict_box axis side sheet z hD.1 hs) hsW)

#print axioms actual_edge_native_hasFDerivAt
#print axioms actual_edge_half_native_strict_box
#print axioms actual_native_edge_flat_covector_chain
#print axioms actual_edge_flat_covector_energy
#print axioms actual_edge_weld_covector_energy
end SAQG.Full.Gravity.ProductScreen
end
