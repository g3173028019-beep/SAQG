import Gravity.Section27ActualTraceCoefficients
import Gravity.Section27WeldFlatArea

/-! Covector matching of the same actual height on each genuine strict
flat-sheet side of an outer weld. The signed square enters with all
measured signs and the true Jacobian, not an abstract conjugacy. The
double-sheet edge is not treated as a strict flat sheet at its seam. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter Topology
namespace SAQG.Full.Gravity.ProductScreen
open LocalPoincare EdgeChart

private theorem strict_box_in_flat_box {z : ℝ×ℝ} (h : z∈strictFlatBox) : z∈flatAreaBox :=
  ⟨⟨h.1.1.le,h.1.2.le⟩,⟨h.2.1.le,h.2.2.le⟩⟩

private theorem actual_flat_to_weld_chart_point (v : Bool×Bool) (s : Bool) (z : ℝ×ℝ)
    (hbox : z∈strictFlatBox) (hW : concreteFlatSheet s z∈ActualWeldOpen v) :
    concreteFlatToWeldOld v s z∈OldWeldAnnulus ∧
    actualScalarChartToScreen (.weld v) (concreteFlatToWeldOld v s z)=concreteFlatSheet s z := by
  let p : ActualWeldOpen v := ⟨concreteFlatSheet s z,hW⟩
  have h := actual_flat_weld_old_coords_eq_chart v s z (strict_box_in_flat_box hbox) hW
  change (actual_weld_annulus_chart v p).val=_ at h
  refine ⟨h ▸ (actual_weld_annulus_chart v p).property,?_⟩
  rw [←h,actual_scalar_weld_native_inverse v (actual_weld_annulus_chart v p),
    Homeomorph.symm_apply_apply]

theorem actual_native_flat_weld_covector_chain (v : Bool×Bool) (s : Bool)
    (u : actualSmoothHeightL2Core) (z : ℝ×ℝ)
    (hbox : z∈strictFlatBox) (hW : concreteFlatSheet s z∈ActualWeldOpen v) :
    actualNativeCovector (.flat s) u z =
      (actualNativeCovector (.weld v) u (concreteFlatToWeldOld v s z)).comp
        (concreteFlatToWeldOldDerivative v s z) := by
  let H := actualSmoothRepresentative u
  have hw := (actual_flat_to_weld_chart_point v s z hbox hW).1
  have hDiff := (actual_smooth_representative_native u (.weld v)).differentiableOn (by simp)
  have hD : DifferentiableAt ℝ (actualScalarPullback (.weld v) H) (concreteFlatToWeldOld v s z) :=
    (hDiff _ hw).differentiableAt (actual_old_weld_annulus_is_open.mem_nhds hw)
  have hj := hD.hasFDerivAt.comp z (actual_concrete_flat_to_weld_old_hasFDerivAt v s z)
  have hg : actualScalarPullback (.flat s) H =ᶠ[𝓝 z]
      actualScalarPullback (.weld v) H ∘ concreteFlatToWeldOld v s := by
    have ho : IsOpen (strictFlatBox ∩ concreteFlatSheet s ⁻¹' ActualWeldOpen v) :=
      (isOpen_Ioo.prod isOpen_Ioo).inter
        ((actual_weld_open_is_open v).preimage (actual_concrete_flat_sheet_continuous s))
    filter_upwards [ho.mem_nhds (show z∈strictFlatBox ∩ concreteFlatSheet s ⁻¹' ActualWeldOpen v
      from ⟨hbox,hW⟩)] with q hq
    change H (concreteFlatSheet s q)=H (actualScalarChartToScreen (.weld v) (concreteFlatToWeldOld v s q))
    rw [(actual_flat_to_weld_chart_point v s q hq.1 hq.2).2]
  exact (hj.congr_of_eventuallyEq hg).fderiv

private theorem flat_covector_evaluation (p : (ℝ×ℝ)→L[ℝ]ℝ) (v : ℝ×ℝ) :
    p v=v.1*p capE₀+v.2*p capE₁ := by
  have hV : v=v.1 • capE₀+v.2 • capE₁ := by ext <;> simp [capE₀,capE₁]
  calc
    p v = p (v.1 • capE₀+v.2 • capE₁) := congrArg p hV
    _ = _ := by simp

theorem actual_flat_weld_covector_energy (v : Bool×Bool) (s : Bool)
    (u : actualSmoothHeightL2Core) (z : ℝ×ℝ)
    (hbox : z∈strictFlatBox) (hW : concreteFlatSheet s z∈ActualWeldOpen v) :
    let p := actualNativeCovector (.flat s) u z
    let q := actualNativeCovector (.weld v) u (concreteFlatToWeldOld v s z)
    let T := actualNativeInverseTriple (.weld v) (concreteFlatToWeldOld v s z)
    flatDot (p capE₀,p capE₁) (p capE₀,p capE₁) =
      dirichletQuad T.1 T.2.1 T.2.2 (q capE₀) (q capE₁) := by
  let L := concreteFlatToWeldOldDerivative v s z
  let Z := registeredCornerAffine v z
  let q := actualNativeCovector (.weld v) u (concreteFlatToWeldOld v s z)
  have hr : cornerRad (concreteFlatToWeldOld v s z)=cornerNormSq Z := by
    unfold concreteFlatToWeldOld cornerRad
    rw [actual_raw_corner_normSq,Real.sqrt_sq]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  dsimp only
  rw [actual_native_flat_weld_covector_chain v s u z hbox hW]
  change (q (L capE₀))*(q (L capE₀))+(q (L capE₁))*(q (L capE₁)) =
    dirichletQuad (4*cornerRad (concreteFlatToWeldOld v s z)) 0
      (4*cornerRad (concreteFlatToWeldOld v s z)) (q capE₀) (q capE₁)
  rw [hr,flat_covector_evaluation q (L capE₀),flat_covector_evaluation q (L capE₁)]
  have h₀ : L capE₀=(-sheetSign v.1*(2*Z.1),-sheetSign v.1*(2*sheetSign s*Z.2)) := by
    unfold L concreteFlatToWeldOldDerivative rawCornerSquareDerivative flatCornerAffineDerivative
    simp only [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    ext <;> simp [capE₀,Z,smul_eq_mul] <;> ring
  have h₁ : L capE₁=(-sheetSign v.2*(-2*Z.2),-sheetSign v.2*(2*sheetSign s*Z.1)) := by
    unfold L concreteFlatToWeldOldDerivative rawCornerSquareDerivative flatCornerAffineDerivative
    simp only [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    ext <;> simp [capE₁,Z,smul_eq_mul] <;> ring
  rw [h₀,h₁]
  rcases v with ⟨v₁,v₂⟩
  cases v₁ <;> cases v₂ <;> cases s <;> simp [sheetSign,cornerNormSq,dirichletQuad] <;> ring

#print axioms actual_native_flat_weld_covector_chain
#print axioms actual_flat_weld_covector_energy
end SAQG.Full.Gravity.ProductScreen
end
