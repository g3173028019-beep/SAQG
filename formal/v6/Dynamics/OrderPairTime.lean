import Dynamics.OrderFraction
import Dynamics.RingPressure

/-! Actual finite-port proper-time charts for the pair and independent
pole fraction. The damping normalization at zero is the same, rather
than chosen separately for the two comparisons. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal Topology
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

theorem portTimeHeat_nonneg (P : SpectralPort ι) (t : ℝ) :
    0 ≤ portTimeHeat P.p P.mass t :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (P.p_nonneg i) (Real.exp_pos _).le)

theorem portTimeHeat_mass_bound (P : SpectralPort ι) (δ t : ℝ)
    (ht : 0 ≤ t) (hg : ∀ i, δ ≤ P.mass i) :
    portTimeHeat P.p P.mass t ≤ Real.exp (-δ*t) := by
  unfold portTimeHeat
  calc
    _ ≤ ∑ i, P.p i*Real.exp (-δ*t) := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
        nlinarith [mul_nonneg (sub_nonneg.2 (hg i)) ht])) (P.p_nonneg i))
    _ = _ := by rw [← Finset.sum_mul,P.p_unit,one_mul]

theorem pairTimeBias_mass_bound (P : SpectralPort ι) (δ T u : ℝ)
    (hT : 0 ≤ T) (hu : u ∈ Icc (0:ℝ) 1) (hg : ∀ i, δ ≤ P.mass i) :
    0 ≤ pairTimeBias P.p P.mass T u ∧ pairTimeBias P.p P.mass T u ≤ Real.exp (-δ*T) := by
  unfold pairTimeBias
  refine ⟨mul_nonneg (portTimeHeat_nonneg _ _) (portTimeHeat_nonneg _ _),?_⟩
  have h₀ := portTimeHeat_mass_bound P δ (T*u) (mul_nonneg hT hu.1) hg
  have h₁ := portTimeHeat_mass_bound P δ (T*(1-u)) (mul_nonneg hT (sub_nonneg.2 hu.2)) hg
  calc
    _ ≤ Real.exp (-δ*(T*u))*Real.exp (-δ*(T*(1-u))) :=
      mul_le_mul h₀ h₁ (portTimeHeat_nonneg _ _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem pairTimeBias_ordered (P : SpectralPort ι) (T u : ℝ) :
    pairTimeBias P.p P.mass T u =
      ∑ i, ∑ j, (P.p i*P.p j)*Real.exp (-T*mix u (P.mass j) (P.mass i)) := by
  unfold pairTimeBias portTimeHeat
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [show -T*mix u (P.mass j) (P.mass i) =
    -P.mass i*(T*u)+ -P.mass j*(T*(1-u)) by unfold mix; ring,Real.exp_add]
  ring

private theorem properTime_exp_integral (d : ℝ) (hd : 0 < d) :
    (∫ t, Real.exp (-t*d) ∂ringTime) = d⁻¹ := by
  have H := integral_exp_mul_Ioi (a:= -d) (neg_lt_zero.2 hd) (0:ℝ)
  unfold ringTime
  rw [show (fun t : ℝ => Real.exp (-t*d)) = (fun t => Real.exp (-d*t)) by funext t; congr 1; ring,
    H,mul_zero,Real.exp_zero,div_neg]
  ring

private theorem properTime_exp_integrable (d : ℝ) (hd : 0 < d) :
    Integrable (fun t => Real.exp (-t*d)) ringTime := by
  have H := integrableOn_exp_mul_Ioi (a:= -d) (neg_lt_zero.2 hd) (0:ℝ)
  change IntegrableOn (fun t : ℝ => Real.exp (-t*d)) (Ioi (0:ℝ)) volume
  simpa only [show (fun t : ℝ => Real.exp (-d*t)) = (fun t => Real.exp (-t*d)) by
    funext t; congr 1; ring] using H

private theorem parameter_exp_transform
    (A B δ : ℝ) (v : ℝ→ℝ) (hd : 0 < δ) (hA : δ ≤ A) (hB : δ ≤ B)
    (hv : Continuous v) (hv₀ : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ v u) :
    (∫ t, ∫ u, Real.exp (-t*(mix u A B+v u)) ∂parameterMeasure ∂ringTime) =
      ∫ u, (mix u A B+v u)⁻¹ ∂parameterMeasure := by
  let F := fun tu : ℝ×ℝ => Real.exp (-tu.1*(mix tu.2 A B+v tu.2))
  have hFc : Continuous F := by unfold F mix; fun_prop
  have hL (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : δ ≤ mix u A B+v u := by
    have hU : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.le⟩
    have hh := hv₀ u hU
    have h₁ := mul_nonneg (sub_nonneg.2 hu.2.le) (sub_nonneg.2 hA)
    have h₂ := mul_nonneg hu.1.le (sub_nonneg.2 hB)
    unfold mix
    linarith
  have hI : Integrable F (ringTime.prod parameterMeasure) := by
    refine ((properTime_exp_integrable δ hd).comp_fst parameterMeasure).mono'
      hFc.measurable.aestronglyMeasurable ?_
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_le hFc.norm.measurable (by fun_prop))).2 ?_
    filter_upwards [ringTime_ae] with t ht
    filter_upwards [parameter_ae] with u hu
    unfold F
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 (hL u hu)) ht.le])
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  filter_upwards [parameter_ae] with u hu
  exact properTime_exp_integral _ (hd.trans_le (hL u hu))

/-- One positive-time/Feynman transform works for a fixed pole shift
and for the actual varying pair shift. All finite spectral weights
are unchanged. -/
theorem loadedFractionTime_transform (P : SpectralPort ι) (δ : ℝ)
    (v : ℝ→ℝ) (hd : 0 < δ) (hg : ∀ i, δ ≤ P.mass i)
    (hv : Continuous v) (hv₀ : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ v u) :
    (∫ t, ∫ u, pairTimeBias P.p P.mass t u*Real.exp (-t*v u) ∂parameterMeasure ∂ringTime) =
      ∑ i, ∑ j, (P.p i*P.p j)*
        (∫ u, (mix u (P.mass j) (P.mass i)+v u)⁻¹ ∂parameterMeasure) := by
  let F := fun i j (tu : ℝ×ℝ) => Real.exp (-tu.1*(mix tu.2 (P.mass j) (P.mass i)+v tu.2))
  have hF (i j : ι) : Continuous (F i j) := by unfold F mix; fun_prop
  have hf (i j : ι) : Integrable (F i j) (ringTime.prod parameterMeasure) := by
    refine ((properTime_exp_integrable δ hd).comp_fst parameterMeasure).mono'
      (hF i j).measurable.aestronglyMeasurable ?_
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_le (hF i j).norm.measurable (by fun_prop))).2 ?_
    filter_upwards [ringTime_ae] with t ht
    filter_upwards [parameter_ae] with u hu
    have hU : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.le⟩
    have hW : δ ≤ mix u (P.mass j) (P.mass i)+v u := by
      have h₁ := mul_nonneg (sub_nonneg.2 hu.2.le) (sub_nonneg.2 (hg j))
      have h₂ := mul_nonneg hu.1.le (sub_nonneg.2 (hg i))
      unfold mix
      linarith [hv₀ u hU]
    unfold F
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hW) ht.le])
  have hTerm (i j : ι) : Integrable (fun tu => (P.p i*P.p j)*F i j tu)
      (ringTime.prod parameterMeasure) := (hf i j).const_mul _
  have hJoint :
      (∫ t, ∫ u, pairTimeBias P.p P.mass t u*Real.exp (-t*v u) ∂parameterMeasure ∂ringTime) =
      ∫ tu, ∑ i, ∑ j, (P.p i*P.p j)*F i j tu ∂(ringTime.prod parameterMeasure) := by
    rw [integral_prod _ (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hTerm i j)))]
    apply integral_congr_ae
    filter_upwards with t
    apply integral_congr_ae
    filter_upwards with u
    rw [pairTimeBias_ordered]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    unfold F
    rw [show -t*(mix u (P.mass j) (P.mass i)+v u) = -t*mix u (P.mass j) (P.mass i)+ -t*v u by ring,
      Real.exp_add]
    ring
  rw [hJoint,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hTerm i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hTerm i j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_const_mul,integral_prod _ (hf i j)]
  rw [parameter_exp_transform (P.mass j) (P.mass i) δ v hd (hg j) (hg i) hv hv₀]

def actualPairTimeResponse (P : SpectralPort ι) (z : ℝ) : ℝ :=
  ∫ t, ∫ u, pairTimeBias P.p P.mass t u*fractionProbe t z u ∂parameterMeasure ∂ringTime

def actualPoleTimeResponse (P : SpectralPort ι) (z : ℝ) : ℝ :=
  ∫ t, (∫ u, pairTimeBias P.p P.mass t u ∂parameterMeasure) *
    (∫ u, fractionProbe t z u ∂parameterMeasure) ∂ringTime

theorem actualPairTime_eq_loaded (S : SpectralPort ι) (c δ z : ℝ)
    (hc : 0 ≤ c) (hd : 0 < δ) (hz : 0 ≤ z) (hg : ∀ i, δ ≤ S.mass i^2) :
    actualPairTimeResponse (loadedPort S c hc) z =
      (loadedFixedMeasure S c δ hc hd hg).response z := by
  let P := loadedPort S c hc
  let v := fun u => parameterFraction u*z
  have hv : Continuous v := by unfold v parameterFraction; fun_prop
  have hv₀ (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ v u :=
    mul_nonneg (mul_nonneg hu.1 (sub_nonneg.2 hu.2)) hz
  have H := loadedFractionTime_transform P δ v hd (loaded_gap S c δ hc hg) hv hv₀
  have hQ (t u : ℝ) : fractionProbe t z u = Real.exp (-t*v u) := by
    unfold fractionProbe v
    congr 1
    ring
  unfold actualPairTimeResponse
  simp_rw [hQ]
  rw [H,loadedFixed_response S c δ z hc hd hg hz]
  rw [← Finset.univ_product_univ,Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  unfold pairParameter loadedPairWeight
  simp only [loadedPairMass_sq,intervalIntegral.integral_of_le zero_le_one,v,P,mul_comm ((loadedPort S c hc).p j)]
  rfl

theorem actualPolePairTime_zero (P : SpectralPort ι) :
    actualPoleTimeResponse P 0 = actualPairTimeResponse P 0 := by
  unfold actualPoleTimeResponse actualPairTimeResponse fractionProbe
  simp only [neg_zero,zero_mul,Real.exp_zero,integral_const,probReal_univ,one_smul,mul_one]

#print axioms loadedFractionTime_transform
#print axioms actualPairTime_eq_loaded
#print axioms actualPolePairTime_zero
end SAQG.Full.Dynamics
