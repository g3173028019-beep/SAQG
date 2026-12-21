import Gravity.Section27ActualTraceCoefficients
import Gravity.Section27WeldCapArea

/-! Same-height covector covariance on actual native cap–weld overlaps.
The derivative is that of the very same smooth height pulled back
through the genuine cap/weld transition, and the inverse quadratic
comparison uses the previously checked entire bilinear metric, not
merely the area Jacobian. Works strictly inside the cap band 3<r<4. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Filter Topology
namespace SAQG.Full.Gravity.ProductScreen
open LocalPoincare

private theorem actual_cap_to_weld_chart_point (v : Bool×Bool) (z : ℝ×ℝ)
    (h₁ : 3<cornerRad z) (h₂ : cornerRad z<4) :
    actual_cap_disk_weld z∈OldWeldAnnulus ∧
    actualScalarChartToScreen (.weld v) (actual_cap_disk_weld z)=capCartesianToScreen v z := by
  have band : z∈NativeCapWeldBand := ⟨h₁,h₂.le⟩
  have hz : z∈capAreaDisk := actual_native_cap_weld_band_inside_disk band
  have hreg : z∈capCartesianToScreen v ⁻¹' actualWeldOldRegion v {actual_cap_disk_weld z} ∩ capAreaDisk := by
    rw [actual_cap_weld_band_preimage]
    exact ⟨rfl,band⟩
  obtain ⟨p,hp,he⟩ := hreg.1
  change (actual_weld_annulus_chart v p).val=actual_cap_disk_weld z at hp
  have hw : actual_cap_disk_weld z∈OldWeldAnnulus := hp ▸ (actual_weld_annulus_chart v p).property
  refine ⟨hw,?_⟩
  rw [←hp,actual_scalar_weld_native_inverse v (actual_weld_annulus_chart v p),
    Homeomorph.symm_apply_apply]
  exact he

theorem actual_native_cap_weld_covector_chain (v : Bool×Bool) (u : actualSmoothHeightL2Core)
    (z : ℝ×ℝ) (h₁ : 3<cornerRad z) (h₂ : cornerRad z<4) :
    actualNativeCovector (.cap v) u z=
      (actualNativeCovector (.weld v) u (actual_cap_disk_weld z)).comp (capCollarDerivative z) := by
  let H := actualSmoothRepresentative u
  have hw := (actual_cap_to_weld_chart_point v z h₁ h₂).1
  have hW := (actual_smooth_representative_native u (.weld v)).differentiableOn (by simp)
  have hD : DifferentiableAt ℝ (actualScalarPullback (.weld v) H) (actual_cap_disk_weld z) :=
    (hW _ hw).differentiableAt (actual_old_weld_annulus_is_open.mem_nhds hw)
  have hj := hD.hasFDerivAt.comp z (actual_cap_weld_hasFDerivAt z h₁)
  have hg : actualScalarPullback (.cap v) H =ᶠ[𝓝 z]
      actualScalarPullback (.weld v) H ∘ actual_cap_disk_weld := by
    have ho : IsOpen (cornerRad ⁻¹' Ioo (3:ℝ) 4) := isOpen_Ioo.preimage actual_corner_radius_continuous
    filter_upwards [ho.mem_nhds (show z∈cornerRad ⁻¹' Ioo (3:ℝ) 4 from ⟨h₁,h₂⟩)] with q hq
    change H (capCartesianToScreen v q)=H (actualScalarChartToScreen (.weld v) (actual_cap_disk_weld q))
    rw [(actual_cap_to_weld_chart_point v q hq.1 hq.2).2]
  exact (hj.congr_of_eventuallyEq hg).fderiv

private theorem cap_covector_evaluation (p : (ℝ×ℝ)→L[ℝ]ℝ) (v : ℝ×ℝ) :
    p v=v.1*p capE₀+v.2*p capE₁ := by
  have hV : v=v.1 • capE₀+v.2 • capE₁ := by ext <;> simp [capE₀,capE₁]
  calc
    p v = p (v.1 • capE₀+v.2 • capE₁) := congrArg p hV
    _ = _ := by simp

private theorem pulled_back_conformal_dual (k a b c d p q : ℝ) (hk : k≠0)
    (hd : (k*(a^2+c^2))*(k*(b^2+d^2))-(k*(a*b+c*d))^2≠0) :
    let D := (k*(a^2+c^2))*(k*(b^2+d^2))-(k*(a*b+c*d))^2
    dirichletQuad ((k*(b^2+d^2))/D) (-(k*(a*b+c*d))/D)
      ((k*(a^2+c^2))/D) (a*p+c*q) (b*p+d*q) = k⁻¹*(p^2+q^2) := by
  dsimp only
  set D := (k*(a^2+c^2))*(k*(b^2+d^2))-(k*(a*b+c*d))^2
  unfold dirichletQuad
  field_simp [hk,hd]
  dsimp only [D]
  ring

/-- Equality of the actual chart energy of the same height on the inner
annulus, using the true rather than an assumed covariance transform. -/
theorem actual_cap_weld_covector_energy (v : Bool×Bool) (u : actualSmoothHeightL2Core)
    (z : ℝ×ℝ) (h₁ : 3<cornerRad z) (h₂ : cornerRad z<4) :
    let p := actualNativeCovector (.cap v) u z
    let q := actualNativeCovector (.weld v) u (actual_cap_disk_weld z)
    let T := actualNativeInverseTriple (.weld v) (actual_cap_disk_weld z)
    actualCapInverseEnergy z (p capE₀,p capE₁)=
      dirichletQuad T.1 T.2.1 T.2.2 (q capE₀) (q capE₁) := by
  let Z := actual_cap_disk_weld z
  let L := capCollarDerivative z
  let a := (L capE₀).1
  let b := (L capE₁).1
  let c := (L capE₀).2
  let d := (L capE₁).2
  let k := oldWeldChartWeight Z
  let q := actualNativeCovector (.weld v) u Z
  have hz := (actual_cap_to_weld_chart_point v z h₁ h₂).1
  have hr : 0<cornerRad Z := (sq_nonneg _ : 0≤weldAnnulusLower).trans_lt hz.1
  have hk : k≠0 := (one_div_pos.mpr (mul_pos (by norm_num) hr)).ne'
  have HA : concreteCapMetric z capE₀ capE₀=k*(a^2+c^2) := by
    rw [←actual_old_weld_metric_cap_pullback z capE₀ capE₀ h₁]
    change k*(a*a+c*c)=k*(a^2+c^2)
    ring
  have HB : concreteCapMetric z capE₀ capE₁=k*(a*b+c*d) :=
    (actual_old_weld_metric_cap_pullback z capE₀ capE₁ h₁).symm
  have HC : concreteCapMetric z capE₁ capE₁=k*(b^2+d^2) := by
    rw [←actual_old_weld_metric_cap_pullback z capE₁ capE₁ h₁]
    change k*(b*b+d*d)=k*(b^2+d^2)
    ring
  have HD : (k*(a^2+c^2))*(k*(b^2+d^2))-(k*(a*b+c*d))^2≠0 := by
    rw [←HA,←HB,←HC]
    exact (actual_cap_area_det_positive z).ne'
  change actualCapInverseEnergy z (actualNativeCovector (.cap v) u z capE₀,
      actualNativeCovector (.cap v) u z capE₁)=
      dirichletQuad (4*cornerRad Z) 0 (4*cornerRad Z) (q capE₀) (q capE₁)
  rw [actual_native_cap_weld_covector_chain v u z h₁ h₂,
    actual_old_weld_inverse_quadratic Z (q capE₀,q capE₁) hr]
  change actualCapInverseEnergy z (q (L capE₀),q (L capE₁)) =
    k⁻¹ * (q capE₀*q capE₀+q capE₁*q capE₁)
  rw [cap_covector_evaluation q (L capE₀),cap_covector_evaluation q (L capE₁)]
  unfold actualCapInverseEnergy concreteCapAreaDet
  rw [HA,HB,HC]
  simpa only [pow_two] using pulled_back_conformal_dual k a b c d (q capE₀) (q capE₁) hk HD

#print axioms actual_native_cap_weld_covector_chain
#print axioms actual_cap_weld_covector_energy
end SAQG.Full.Gravity.ProductScreen
end
