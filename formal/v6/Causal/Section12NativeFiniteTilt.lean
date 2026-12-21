import Causal.Section12NativeOffAxisHessian
import Causal.Section12UniformInterior
/-! Nonvacuous finite-ray assertion: at each original noncollapsed width
all branch, flatness and positivity conditions follow from the physical geometry. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12 Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 600000

theorem lineLength_axis_positive {x y : ℝ} (A : 1≤x) (W : x≤y) (B : y≤3) (i : Link) :
    0<lineLength x y 0 0 i := by
  have hx : 0≤x := by linarith
  have hy : 0≤y := hx.trans W
  have xy := mul_nonneg hx hy
  cases i <;> norm_num [lineLength,middleMetricLinear,lateralPoint,actualShellVector,obliqueReferencePoint,
     referenceMetric,referenceTiltForm,obliqueEuclidean,referenceAlpha] <;> nlinarith only [A,W,B,xy]

def tiltPos (x y h b : ℝ) : Prop :=
  let L := measuredStarL x y h b
  0<L.E ∧ 0<L.U ∧ 0<L.V ∧ L.E+h*L.U/(1-h)≠0 ∧ L.E-h*L.V/(1+h)≠0

theorem lineLength_continuous (i : Link) :
    Continuous (fun v : (ℝ×ℝ)×(ℝ×ℝ) => lineLength v.1.1 v.1.2 v.2.1 v.2.2 i) := by
  unfold lineLength lateralPoint middleMetricLinear
  dsimp only [LinearMap.coe_mk,AddHom.coe_mk,referenceMetric,referenceTiltForm,obliqueEuclidean]
  fun_prop

theorem measured_lateral_pos_near {x y : ℝ} (A : 1≤x) (W : x≤y) (B : y≤3) :
    ∀ᶠ hb : ℝ×ℝ in 𝓝 (0,0), tiltPos x y hb.1 hb.2 := by
  let L := fun hb : ℝ×ℝ => measuredStarL x y hb.1 hb.2
  have ci (i : Link) : Continuous (fun hb : ℝ×ℝ => lineLength x y hb.1 hb.2 i) := by
    unfold lineLength lateralPoint middleMetricLinear
    dsimp only [LinearMap.coe_mk,AddHom.coe_mk,referenceMetric,referenceTiltForm,obliqueEuclidean]
    fun_prop
  have ce : Continuous (fun hb => (L hb).E) := ((ci .E₁|>.add (ci .E₂)).add (ci .E₃)).div_const 3
  have cu := ci .U;have cv := ci .V
  have e : 0<(L (0,0)).E := div_pos (add_pos (add_pos (lineLength_axis_positive A W B .E₁)
    (lineLength_axis_positive A W B .E₂)) (lineLength_axis_positive A W B .E₃)) (by norm_num)
  have u := lineLength_axis_positive A W B .U;have v := lineLength_axis_positive A W B .V
  have m : ContinuousAt (fun hb : ℝ×ℝ => (L hb).E+hb.1*(L hb).U/(1-hb.1)) (0,0) :=
    ce.continuousAt.add ((continuous_fst.continuousAt.mul cu.continuousAt).div
      (continuousAt_const.sub continuous_fst.continuousAt) (by norm_num))
  have n : ContinuousAt (fun hb : ℝ×ℝ => (L hb).E-hb.1*(L hb).V/(1+hb.1)) (0,0) :=
    ce.continuousAt.sub ((continuous_fst.continuousAt.mul cv.continuousAt).div
      (continuousAt_const.add continuous_fst.continuousAt) (by norm_num))
  have em := m.eventually_ne (y:=0) (by simpa using e.ne')
  have en := n.eventually_ne (y:=0) (by simpa using e.ne')
  filter_upwards [ce.continuousAt.eventually (eventually_gt_nhds e),
    cu.continuousAt.eventually (eventually_gt_nhds u),cv.continuousAt.eventually (eventually_gt_nhds v),
    em,en] with hb e u v m n
  exact ⟨e,u,v,m,n⟩

theorem finite_native_schur_near {x y : ℝ} (A : 1≤x) (W : x<y) (B : y≤3)
    (h b c : ℝ) (hc : 0<c) (a : RegisteredOpenHinge→ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0,
    let H := t*h; let β := t*b; let d := lateralLineRegistration x y H β; let L := measuredStarL x y H β;
    -1/(x*y*srcTiltedMixed d c a)=
      (16*√referenceCellVolumeSquare/(9*c))*(y-x)/(x*y)*wedgeRate L.E L.U L.V H := by
  let F := fun t : ℝ => (t*h,t*b)
  have C : Continuous F := by dsimp [F];fun_prop
  have T : Tendsto F (𝓝 0) (𝓝 (0,0)) := by simpa [F] using C.continuousAt.tendsto (x:=(0:ℝ))
  have hh : ∀ᶠ t : ℝ in 𝓝 0, |t*h|<1 := by
    have f : Continuous (fun t : ℝ => |t*h|) := by fun_prop
    exact f.continuousAt.eventually (eventually_lt_nhds (by norm_num))
  have E (t : ℝ) : lateralLineRegistration x y (t*h) (t*b) =
      lateralRegistration x y (t*(h+b*x)) (t*(h+b*y)) := by unfold lateralLineRegistration;congr 1 <;> ring
  filter_upwards [T.eventually (native_tilted_branches_open A W B),T.eventually lineA_near_origin_pos,
    T.eventually (measured_lateral_pos_near A W.le B),hh,finite_flat_defects_near A W B (h+b*x) (h+b*y)] with t s a₁ p h₁ z
  exact native_tilted_schur (by linarith only [A]) W a₁ h₁ s.1 s.2 (by rwa [E]) c a hc p

#print axioms lineLength_axis_positive
#print axioms lineLength_continuous
#print axioms measured_lateral_pos_near
#print axioms finite_native_schur_near
end
end SAQG.Causal.FacetTransport
