import Gravity.Section27CapWeldDisk

/-! Smooth physical compatibility of the particular cap-disk weld with
the old corner coordinates on their common annulus. This strengthens
the global topological disk map to the actual smooth inverse branches
required for gluing the metric on the collar. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace SAQG.Full.Gravity.ProductScreen

private theorem weldNormSmooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cornerNormSq :=
  (contDiff_fst.pow 2).add (contDiff_snd.pow 2)

theorem actual_cap_weld_smooth_away_from_centre (z : ℝ×ℝ) (hz : 0<cornerNormSq z) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) actual_cap_disk_weld z := by
  have hR : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cornerRad z :=
    weldNormSmooth.contDiffAt.sqrt hz.ne'
  have hRne : cornerRad z≠0 := (Real.sqrt_pos.mpr hz).ne'
  have hW := concreteWeldRadius_smooth.contDiffAt.comp z hR
  have HF := (hW.pow 2).div hR hRne
  have h := (HF.mul contDiff_fst.contDiffAt).prodMk (HF.mul contDiff_snd.contDiffAt)
  apply h.congr_of_eventuallyEq
  have hm : z∈{q : ℝ×ℝ | (0:ℝ)<cornerNormSq q} := hz
  filter_upwards [(isOpen_lt continuous_const weldNormSmooth.continuous).mem_nhds hm] with q hq
  have hn : cornerRad q≠0 := (Real.sqrt_pos.mpr (show 0<cornerNormSq q from hq)).ne'
  simp [actual_cap_disk_weld,capWeldFactor,cornerScale,hn,Function.comp_def]

def actual_cap_collar_inverse (Z : ℝ×ℝ) : ℝ×ℝ :=
  cornerScale ((Real.sqrt (cornerRad Z)-concreteWeldIntercept)/cornerRad Z) Z

theorem actual_cap_collar_inverse_smooth (Z : ℝ×ℝ) (h : 0<cornerNormSq Z) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) actual_cap_collar_inverse Z := by
  have hR : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cornerRad Z :=
    weldNormSmooth.contDiffAt.sqrt h.ne'
  have hn : cornerRad Z≠0 := (Real.sqrt_pos.mpr h).ne'
  have h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ℝ×ℝ => (Real.sqrt (cornerRad q)-concreteWeldIntercept)/cornerRad q) Z :=
    ((hR.sqrt hn).sub (contDiffAt_const (c:=concreteWeldIntercept))).div hR hn
  exact (h.mul contDiff_fst.contDiffAt).prodMk (h.mul contDiff_snd.contDiffAt)

theorem actual_cap_collar_inverse_true (z : ℝ×ℝ) (h : 3≤cornerRad z) :
    actual_cap_collar_inverse (actual_cap_disk_weld z)=z := by
  have h0 : 0<cornerRad z := by linarith
  have hw : concreteWeldRadius (cornerRad z)=cornerRad z+concreteWeldIntercept :=
    concreteWeldRadius_collar _ (by linarith)
  have hw' : 0<concreteWeldRadius (cornerRad z) := by
    rw [hw]
    exact add_pos_of_pos_of_nonneg h0 concreteWeldIntercept_bounds.1
  unfold actual_cap_collar_inverse
  rw [actual_cap_disk_weld_radius,Real.sqrt_sq hw'.le]
  have hs : concreteWeldRadius (cornerRad z)-concreteWeldIntercept=cornerRad z := by
    rw [hw,add_sub_cancel_right]
  rw [hs]
  change cornerScale (cornerRad z/(concreteWeldRadius (cornerRad z))^2)
    (actual_cap_disk_weld z)=z
  rw [actual_cap_disk_weld,capWeldFactor,if_neg h0.ne']
  apply Prod.ext
  · change cornerRad z/(concreteWeldRadius (cornerRad z))^2*
      ((concreteWeldRadius (cornerRad z))^2/cornerRad z*z.1)=z.1
    field_simp [h0.ne',hw'.ne'] <;> ring
  · change cornerRad z/(concreteWeldRadius (cornerRad z))^2*
      ((concreteWeldRadius (cornerRad z))^2/cornerRad z*z.2)=z.2
    field_simp [h0.ne',hw'.ne'] <;> ring

theorem actual_weld_radial_rescale_preserves_angle
    (z v : ℝ×ℝ) (a da : ℝ) (ha : a≠0) (hz : cornerNormSq z≠0) :
    angularForm (cornerScale a z) (cornerScale a v+cornerScale da z)=angularForm z v := by
  have hn : cornerNormSq (cornerScale a z)=a^2*cornerNormSq z := by
    simp [cornerNormSq,cornerScale] <;> ring
  unfold angularForm
  rw [hn]
  field_simp [ha,hz]
  simp [cornerScale,cornerNormSq] <;> ring

#print axioms actual_cap_weld_smooth_away_from_centre
#print axioms actual_cap_collar_inverse_smooth
#print axioms actual_cap_collar_inverse_true
#print axioms actual_weld_radial_rescale_preserves_angle
end SAQG.Full.Gravity.ProductScreen
