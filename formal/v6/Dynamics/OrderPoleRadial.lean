import Dynamics.OrderPoleTime

/-! Check ord:three’s pole formula, with the radial spectral
argument shift applied to the *original* loaded resolvent. The
independent fraction and its mass-mixture transform are now exact. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

private theorem radialTail_integral (d : ℝ) (hd : 0 < d) :
    (∫ t, ((t+d)^2)⁻¹ ∂ringTime) = d⁻¹ := by
  have H := plane_resolvent_square d hd
  rw [radial_square_integral (fun t : ℝ => ((t+d)^2)⁻¹)] at H
  exact mul_left_cancel₀ Real.pi_ne_zero H

private theorem radialTail_integrable (d : ℝ) (hd : 0 < d) :
    Integrable (fun t => ((t+d)^2)⁻¹) ringTime := by
  let f := fun t : ℝ => (t^2)⁻¹
  have Himage : (fun t : ℝ => t+d) '' Ioi 0 = Ioi d := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      change d < x+d
      linarith [show 0 < x from hx]
    · intro ht
      exact ⟨t-d, (sub_pos.2 ht : 0 < t-d), by ring⟩
  have hf : IntegrableOn f (Ioi d) :=
    (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hd).congr_fun
      (fun t ht => by
        change t ^ (-2:ℝ) = (t^2)⁻¹
        rw [Real.rpow_neg (hd.trans (show d<t from ht)).le,Real.rpow_two]) measurableSet_Ioi
  have hD (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun t : ℝ => t+d) 1 (Ioi 0) t := by
    simpa using ((hasDerivAt_id t).add_const d).hasDerivWithinAt
  have HI := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hD
    (add_left_injective d).injOn f).1 (Himage.symm ▸ hf)
  change IntegrableOn (fun t => ((t+d)^2)⁻¹) (Ioi (0:ℝ))
  simpa [f] using HI

private theorem radialCross_integrable (A B δ : ℝ) (hd : 0 < δ) (hA : δ ≤ A) (hB : δ ≤ B) :
    Integrable (fun l => (l+A)⁻¹*(l+B)⁻¹) ringTime := by
  refine (radialTail_integrable δ hd).mono' (by fun_prop) ?_
  filter_upwards [ringTime_ae] with l hl
  have hl' : 0 < l+δ := by positivity
  have h1 : 0 < l+A := hl'.trans_le (by linarith)
  have h2 : 0 < l+B := hl'.trans_le (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 h1.le) (inv_nonneg.2 h2.le)),← inv_pow,pow_two]
  exact mul_le_mul (inv_anti₀ hl' (by linarith)) (inv_anti₀ hl' (by linarith))
    (inv_nonneg.2 h2.le) (inv_nonneg.2 hl'.le)

theorem radialCross_feynman (A B δ : ℝ) (hd : 0 < δ) (hA : δ ≤ A) (hB : δ ≤ B) :
    (∫ l, (l+A)⁻¹*(l+B)⁻¹ ∂ringTime) =
      ∫ u, (mix u A B)⁻¹ ∂parameterMeasure := by
  let F := fun q : ℝ×ℝ => ((q.1+mix q.2 A B)^2)⁻¹
  have hF : Measurable F := by unfold F mix; fun_prop
  have hL (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : δ ≤ mix u A B := by
    unfold mix
    linarith [mul_nonneg (sub_nonneg.2 hu.2.le) (sub_nonneg.2 hA),mul_nonneg hu.1.le (sub_nonneg.2 hB)]
  have hI : Integrable F (ringTime.prod parameterMeasure) := by
    refine ((radialTail_integrable δ hd).comp_fst parameterMeasure).mono' hF.aestronglyMeasurable ?_
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_le hF.norm (by fun_prop))).2 ?_
    filter_upwards [ringTime_ae] with l hl
    filter_upwards [parameter_ae] with u hu
    have hD : 0 < l+δ := by positivity
    unfold F
    rw [Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
    exact inv_anti₀ (pow_pos hD _) (pow_le_pow_left₀ hD.le (by linarith [hL u hu]) 2)
  calc
    _ = ∫ l, ∫ u, F (l,u) ∂parameterMeasure ∂ringTime := by
      apply integral_congr_ae
      filter_upwards [ringTime_ae] with l hl
      rw [feynman_parameter (l+A) (l+B) (by linarith) (by linarith)]
      unfold parameterMeasure
      rw [intervalIntegral.integral_of_le zero_le_one]
      apply integral_congr_ae
      filter_upwards with u
      unfold F
      rw [show mix u (l+A) (l+B)=l+mix u A B by unfold mix; ring]
    _ = ∫ u, ∫ l, F (l,u) ∂ringTime ∂parameterMeasure := integral_integral_swap hI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [parameter_ae] with u hu
      exact radialTail_integral _ (hd.trans_le (hL u hu))

/-- Actual pole kernel before the load rectangle, written radially as
ord:three. The resolved pair sum at the same constant shift is
derived by the same positive Feynman operation. -/
theorem loadedPole_radial_shift (S : SpectralPort ι) (c δ v : ℝ) (hc : 0 ≤ c)
    (hd : 0 < δ) (hv : 0 ≤ v) (hg : ∀ i, δ ≤ S.mass i^2) :
    let P := loadedPort S c hc
    (∫ l, (compressedPort S.dynamics c (l+v))^2 ∂ringTime) =
      ∑ i, ∑ j, (P.p i*P.p j)*(∫ u, (mix u (P.mass j) (P.mass i)+v)⁻¹ ∂parameterMeasure) := by
  intro P
  let F := fun i j l => (P.p i*P.p j)*(l+(P.mass j+v))⁻¹*(l+(P.mass i+v))⁻¹
  have hG (i : ι) : δ ≤ P.mass i+v := (loaded_gap S c δ hc hg i).trans (le_add_of_nonneg_right hv)
  have hI (i j : ι) : Integrable (F i j) ringTime := by
    have h := (radialCross_integrable (P.mass j+v) (P.mass i+v) δ hd (hG j) (hG i)).const_mul
      (P.p i*P.p j)
    convert h using 1
    funext l
    unfold F
    ring
  have H : (∫ l, (compressedPort S.dynamics c (l+v))^2 ∂ringTime) =
      ∫ l, ∑ i, ∑ j, F i j l ∂ringTime := by
    apply integral_congr_ae
    filter_upwards [ringTime_ae] with l hl
    rw [loaded_spectral_port S c (l+v) hc (by positivity),pow_two]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    unfold F
    change P.p i/(l+v+P.mass i)*(P.p j/(l+v+P.mass j)) = _
    rw [show l+v+P.mass i=l+(P.mass i+v) by ring,
      show l+v+P.mass j=l+(P.mass j+v) by ring]
    ring
  rw [H,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hI i j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have he : F i j = fun l => (P.p i*P.p j)*((l+(P.mass j+v))⁻¹*(l+(P.mass i+v))⁻¹) := by
    funext l
    unfold F
    ring
  rw [he,integral_const_mul,radialCross_feynman _ _ δ hd (hG j) (hG i)]
  simp only [show ∀ u, mix u (P.mass j+v) (P.mass i+v)=mix u (P.mass j) (P.mass i)+v from
    fun u => by unfold mix; ring]

def actualPoleRadial (S : SpectralPort ι) (c z : ℝ) : ℝ :=
  ∫ v, ∫ l, (compressedPort S.dynamics c (l+parameterFraction v*z))^2 ∂ringTime ∂parameterMeasure

theorem actualPoleRadial_eq_time (S : SpectralPort ι) (c δ z : ℝ) (hc : 0 ≤ c)
    (hd : 0 < δ) (hz : 0 ≤ z) (hg : ∀ i, δ ≤ S.mass i^2) :
    actualPoleRadial S c z=actualPoleTimeResponse (loadedPort S c hc) z := by
  rw [actualPoleTime_exact_independent (loadedPort S c hc) δ z hd hz (loaded_gap S c δ hc hg)]
  unfold actualPoleRadial
  apply integral_congr_ae
  filter_upwards [parameter_ae] with v hv
  exact loadedPole_radial_shift S c δ (parameterFraction v*z) hc hd
    (mul_nonneg (mul_nonneg hv.1.le (sub_nonneg.2 hv.2.le)) hz) hg

theorem actualPoleRadial_lt_pair (S : SpectralPort ι) (c δ z : ℝ) (hc : 0 ≤ c)
    (hd : 0 < δ) (hz : 0 < z) (hg : ∀ i, δ ≤ S.mass i^2)
    (hs : baseVisibleSpread S) :
    actualPoleRadial S c z < (loadedFixedMeasure S c δ hc hd hg).response z := by
  rw [actualPoleRadial_eq_time S c δ z hc hd hz.le hg]
  exact actualLoadedPolePair_strict S c δ z hc hd hz hg hs

#print axioms loadedPole_radial_shift
#print axioms actualPoleRadial_lt_pair
end SAQG.Full.Dynamics
