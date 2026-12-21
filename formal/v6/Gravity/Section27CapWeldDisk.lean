import Gravity.Section27CornerMetric
import Gravity.Section27WeldRadius

/-! Genuine polar-angle-preserving disk weld from the new smooth cap
coordinates to the old corner-square chart. The old chart's radius is
the square of its physical flat radius. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace SAQG.Full.Gravity.ProductScreen

def cornerScale (a : ℝ) (z : ℝ×ℝ) : ℝ×ℝ := (a*z.1,a*z.2)

theorem corner_scale_rad (a : ℝ) (ha : 0≤a) (z : ℝ×ℝ) :
    cornerRad (cornerScale a z)=a*cornerRad z := by
  change Real.sqrt ((a*z.1)^2+(a*z.2)^2)=a*Real.sqrt (z.1^2+z.2^2)
  have h : (a*z.1)^2+(a*z.2)^2=a^2*(z.1^2+z.2^2) := by ring
  rw [h,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]

theorem cornerRad_eq_zero_iff (z : ℝ×ℝ) : cornerRad z=0 ↔ z=0 := by
  constructor
  · intro h
    have e : (cornerRad z)^2=cornerNormSq z :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [h,zero_pow (by decide : (2:ℕ)≠0)] at e
    change (0:ℝ)=z.1^2+z.2^2 at e
    have hx : z.1=0 := by
      by_contra hne
      nlinarith only [e,sq_pos_of_ne_zero hne,sq_nonneg z.2]
    have hy : z.2=0 := by
      by_contra hne
      nlinarith only [e,sq_nonneg z.1,sq_pos_of_ne_zero hne]
    exact Prod.ext hx hy
  · rintro rfl
    simp [cornerRad,cornerNormSq]

def capWeldFactor (r : ℝ) : ℝ := if r=0 then 0 else (concreteWeldRadius r)^2/r

def actual_cap_disk_weld (z : ℝ×ℝ) : ℝ×ℝ :=
  cornerScale (capWeldFactor (cornerRad z)) z

theorem capWeldFactor_continuous : Continuous capWeldFactor := by
  refine continuous_iff_continuousAt.mpr fun r=>?_ 
  by_cases h : r=0
  · subst r
    apply continuous_id.continuousAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show (0:ℝ)<1 by norm_num)] with x hx
    have hx' : x≤1 := (show x<1 from hx).le
    by_cases he : x=0
    · simp [capWeldFactor,he]
    · rw [capWeldFactor,if_neg he,concreteWeldRadius_interior x hx']
      field_simp [he] <;> rfl
  · have hc := (concreteWeldRadius_smooth.continuous.continuousAt.pow 2).div continuous_id.continuousAt h
    apply hc.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds h] with x hx
    simp [capWeldFactor,hx]

theorem actual_cap_disk_weld_continuous : Continuous actual_cap_disk_weld := by
  have hR : Continuous cornerRad :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hc := capWeldFactor_continuous.comp hR
  exact (hc.mul continuous_fst).prodMk (hc.mul continuous_snd)

theorem actual_cap_disk_weld_radius (z : ℝ×ℝ) :
    cornerRad (actual_cap_disk_weld z)=(concreteWeldRadius (cornerRad z))^2 := by
  have hr : 0≤cornerRad z := Real.sqrt_nonneg _
  by_cases h : cornerRad z=0
  · rw [(cornerRad_eq_zero_iff z).mp h] at *
    have h0 : cornerRad (0:ℝ×ℝ)=0 := (cornerRad_eq_zero_iff 0).2 rfl
    simp [actual_cap_disk_weld,h0,capWeldFactor,cornerScale,concreteWeldRadius_interior,cornerRad,cornerNormSq]
  · have hp : 0<cornerRad z := lt_of_le_of_ne hr (Ne.symm h)
    have hc : 0≤capWeldFactor (cornerRad z) := by
      rw [capWeldFactor,if_neg h]; positivity
    rw [actual_cap_disk_weld,corner_scale_rad _ hc,capWeldFactor,if_neg h]
    field_simp [h]

private theorem weld_radius_nonneg {u : ℝ} (hu : 0≤u) : 0≤concreteWeldRadius u := by
  have h := concreteWeldRadius_increasing.monotone hu
  rwa [concreteWeldRadius_interior 0 (by norm_num)] at h

def capDiskWeldToCorner : CornerDisc 4→CornerDisc ((concreteWeldRadius 4)^2) := fun z =>
  ⟨actual_cap_disk_weld z.val,by
    have hs : (cornerRad z.val)^2=cornerNormSq z.val :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hr : cornerRad z.val≤4 := (sq_le_sq₀
        (show 0≤cornerRad z.val from Real.sqrt_nonneg _) (by norm_num)).mp (by
      rw [hs]
      exact z.property)
    have hσ := concreteWeldRadius_increasing.monotone hr
    have hq := pow_le_pow_left₀ (weld_radius_nonneg (Real.sqrt_nonneg _)) hσ 2
    have hs' : (cornerRad (actual_cap_disk_weld z.val))^2=cornerNormSq (actual_cap_disk_weld z.val) :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [←hs',actual_cap_disk_weld_radius]
    exact pow_le_pow_left₀ (sq_nonneg _) hq 2⟩

theorem actual_cap_disk_weld_bijective : Function.Bijective capDiskWeldToCorner := by
  constructor
  · intro z w h
    have hv := congrArg Subtype.val h
    change actual_cap_disk_weld z.val=actual_cap_disk_weld w.val at hv
    have hr := congrArg cornerRad hv
    simp only [actual_cap_disk_weld_radius] at hr
    have hre : cornerRad z.val=cornerRad w.val := concreteWeldRadius_increasing.injective
      ((sq_eq_sq₀ (weld_radius_nonneg (Real.sqrt_nonneg _))
        (weld_radius_nonneg (Real.sqrt_nonneg _))).mp hr)
    apply Subtype.ext
    by_cases h0 : cornerRad z.val=0
    · rw [(cornerRad_eq_zero_iff _).mp h0,(cornerRad_eq_zero_iff _).mp (hre.symm.trans h0)]
    · have h1 : 0<cornerRad z.val := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have h2 : 0<concreteWeldRadius (cornerRad z.val) := by
        have hh := concreteWeldRadius_increasing h1
        rwa [concreteWeldRadius_interior 0 (by norm_num)] at hh
      have hf : capWeldFactor (cornerRad z.val)≠0 := by
        unfold capWeldFactor
        rw [if_neg h0]
        exact div_ne_zero (pow_ne_zero _ h2.ne') h0
      change cornerScale (capWeldFactor (cornerRad z.val)) z.val=
        cornerScale (capWeldFactor (cornerRad w.val)) w.val at hv
      rw [←hre] at hv
      exact Prod.ext ((mul_left_cancel₀ hf) (congrArg Prod.fst hv))
        ((mul_left_cancel₀ hf) (congrArg Prod.snd hv))
  · intro Z
    let t := Real.sqrt (cornerRad Z.val)
    have ht : 0≤t := Real.sqrt_nonneg _
    have ht₂ : t^2=cornerRad Z.val := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hZ₂ : (cornerRad Z.val)^2=cornerNormSq Z.val :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hZlim : cornerRad Z.val≤(concreteWeldRadius 4)^2 :=
      (sq_le_sq₀ (show 0≤cornerRad Z.val from Real.sqrt_nonneg _)
        (sq_nonneg _)).mp (by rw [hZ₂]; exact Z.property)
    have hlim : t≤concreteWeldRadius 4 :=
      (sq_le_sq₀ ht (weld_radius_nonneg (by norm_num))).mp (by rw [ht₂]; exact hZlim)
    obtain ⟨r,hr⟩ := actual_concrete_cap_radial_weld_homeomorphism.surjective ⟨t,ht,hlim⟩
    have he : concreteWeldRadius r.val=t := congrArg Subtype.val hr
    by_cases h0 : cornerRad Z.val=0
    · have hz : Z.val=0 := (cornerRad_eq_zero_iff _).mp h0
      refine ⟨⟨0,by norm_num [cornerNormSq]⟩, ?_⟩
      apply Subtype.ext
      change actual_cap_disk_weld 0=Z.val
      rw [hz]
      simp [actual_cap_disk_weld,cornerScale]
    · have hp : 0<cornerRad Z.val := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hr0 : r.val≠0 := by
        intro hn
        rw [hn,concreteWeldRadius_interior 0 (by norm_num)] at he
        exact h0 (ht₂.symm.trans (by rw [←he]; norm_num))
      let z := cornerScale (r.val/cornerRad Z.val) Z.val
      have hz : cornerRad z=r.val := by
        rw [corner_scale_rad _ (div_nonneg r.property.1 hp.le)]
        field_simp [h0]
      have hs : (cornerRad z)^2=cornerNormSq z := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hzr : cornerNormSq z≤(4:ℝ)^2 := by rw [←hs,hz]; exact pow_le_pow_left₀ r.property.1 r.property.2 2
      refine ⟨⟨z,hzr⟩,Subtype.ext ?_⟩
      change actual_cap_disk_weld z=Z.val
      rw [actual_cap_disk_weld,hz,capWeldFactor,if_neg hr0,he,ht₂]
      unfold z cornerScale
      apply Prod.ext
      · change cornerRad Z.val/r.val*(r.val/cornerRad Z.val*Z.val.1)=Z.val.1
        field_simp [hr0,h0]
      · change cornerRad Z.val/r.val*(r.val/cornerRad Z.val*Z.val.2)=Z.val.2
        field_simp [hr0,h0]

def actual_cap_disk_to_old_corner_homeomorphism :
    CornerDisc 4 ≃ₜ CornerDisc ((concreteWeldRadius 4)^2) := by
  have hK : IsCompact {z : ℝ×ℝ | cornerNormSq z≤(4:ℝ)^2} := by
    have hc : Continuous cornerNormSq := (continuous_fst.pow 2).add (continuous_snd.pow 2)
    refine (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-4:ℝ) 4 ×ˢ Icc (-4:ℝ) 4)).of_isClosed_subset
      (isClosed_le hc continuous_const) ?_
    intro z hz
    change z.1^2+z.2^2≤(4:ℝ)^2 at hz
    refine ⟨abs_le.mp ((sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp ?_),
      abs_le.mp ((sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp ?_)⟩
    · rw [sq_abs]; nlinarith only [hz,sq_nonneg z.2]
    · rw [sq_abs]; nlinarith only [hz,sq_nonneg z.1]
  letI : CompactSpace (CornerDisc 4) := isCompact_iff_compactSpace.mp hK
  let E := Equiv.ofBijective capDiskWeldToCorner actual_cap_disk_weld_bijective
  apply Continuous.homeoOfEquivCompactToT2 (f:=E)
  change Continuous capDiskWeldToCorner
  unfold capDiskWeldToCorner
  exact (actual_cap_disk_weld_continuous.comp continuous_subtype_val).subtype_mk _

#print axioms actual_cap_disk_weld_radius
#print axioms actual_cap_disk_weld_bijective
#print axioms actual_cap_disk_to_old_corner_homeomorphism
end SAQG.Full.Gravity.ProductScreen
