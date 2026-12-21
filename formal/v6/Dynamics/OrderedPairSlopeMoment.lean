import Dynamics.OrderRegularPart
import Dynamics.OrderExposureMeasuredMoments
import Dynamics.OrderTimeChart
import Dynamics.OrderedPairSlopeFinite

/-! First ordered-pair moment as the manuscript's actual radial square. -/
namespace SAQG.Full.Dynamics
open Set Filter MeasureTheory SAQG.Quantum
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

private theorem actual_gamma_slope (d : ℝ) (hd : 0<d) :
    (∫ t, t*Real.exp (-t*d) ∂ringTime) = (d^2)⁻¹ := by
  have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=d) (by norm_num) hd
  have h₂ : Real.Gamma (2:ℝ) = 1 := by
    simpa only [one_add_one_eq_two,Real.Gamma_one,mul_one] using (Real.Gamma_add_one (s:=1) one_ne_zero)
  simpa only [ringTime,show (2:ℝ)-1=1 by norm_num,Real.rpow_one,h₂,mul_one,
    Real.rpow_two,one_div d,inv_pow,
    show ∀ t:ℝ, -t*d= -(d*t) by intro t; ring] using H

theorem pairTimeMoment_one_feynman (P : SpectralPort ι) (δ : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤P.mass i) :
    pairTimeMoment P 1 =
      ∑ i, ∑ j, P.p i*P.p j*(∫ u in (0:ℝ)..1,
         u*(1-u)/(P.mass j+(P.mass i-P.mass j)*u)^2) := by
  let F := fun i j (q : ℝ×ℝ) =>
    (q.1*Real.exp (-q.1*mix q.2 (P.mass j) (P.mass i)))*parameterFraction q.2
  have hF (i j : ι) : Continuous (F i j) := by unfold F mix parameterFraction; fun_prop
  have H := scaledGamma_integrable 2 δ (by norm_num) hd
  have hH : Integrable (fun t : ℝ => t*Real.exp (-(δ*t))) ringTime := by
    simpa only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one] using H
  have hf (i j : ι) : Integrable (F i j) (ringTime.prod parameterMeasure) := by
    refine (hH.comp_fst parameterMeasure).mono' (hF i j).measurable.aestronglyMeasurable ?_
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_le (hF i j).norm.measurable (by fun_prop))).2 ?_
    filter_upwards [ringTime_ae] with t ht
    filter_upwards [parameter_ae] with u hu
    have hδ : δ ≤ mix u (P.mass j) (P.mass i) := by
      unfold mix
      linarith [mul_nonneg (sub_nonneg.mpr hu.2.le) (sub_nonneg.mpr (hg j)),
        mul_nonneg hu.1.le (sub_nonneg.mpr (hg i))]
    have h0 : 0≤parameterFraction u := mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)
    have h1 : parameterFraction u≤1 := by
      unfold parameterFraction
      exact (mul_le_of_le_one_right hu.1.le (by linarith [hu.1])).trans hu.2.le
    have hW : Real.exp (-t*mix u (P.mass j) (P.mass i)) ≤ Real.exp (-(δ*t)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hδ)])
    unfold F
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ t*Real.exp (-t*mix u (P.mass j) (P.mass i)) :=
        mul_le_of_le_one_right (by positivity) h1
      _ ≤ _ := mul_le_mul_of_nonneg_left hW ht.le
  have hw (i j : ι) : Integrable (fun q => (P.p i*P.p j)*F i j q)
      (ringTime.prod parameterMeasure) := (hf i j).const_mul _
  have he : pairTimeMoment P 1 =
      ∫ q, ∑ i, ∑ j, (P.p i*P.p j)*F i j q ∂(ringTime.prod parameterMeasure) := by
    rw [integral_prod _ (integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hw i j)))]
    unfold pairTimeMoment
    apply integral_congr_ae
    filter_upwards with t
    apply integral_congr_ae
    filter_upwards with u
    rw [pairTimeBias_ordered]
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold F fractionTimePower
    simp only [pow_one]
    ring
  rw [he,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hw i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hw i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,integral_prod_symm _ (hf i j),
    intervalIntegral.integral_of_le zero_le_one]
  congr 1
  change (∫ u, (∫ t, F i j (t,u) ∂ringTime) ∂parameterMeasure) = _
  apply integral_congr_ae
  filter_upwards [parameter_ae] with u hu
  have hm : 0 < mix u (P.mass j) (P.mass i) := by
    unfold mix
    exact add_pos (mul_pos (sub_pos.mpr hu.2) (P.positive j))
      (mul_pos hu.1 (P.positive i))
  dsimp only [F,Prod.fst,Prod.snd]
  rw [integral_mul_const,actual_gamma_slope _ hm,
    show mix u (P.mass j) (P.mass i)=P.mass j+(P.mass i-P.mass j)*u by unfold mix; ring]
  unfold parameterFraction
  ring

theorem actualFixedPairCoefficient_radial (S : SpectralPort ι) (c : Ici (0:ℝ))
    (δ : ℝ) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    actualFixedPairCoefficient S c 1 =
      ∫ L in Ioi (0:ℝ),
        L*(deriv (compressedPort S.dynamics c) L)^2 := by
  let P := loadedPort S c c.property
  have hEq :
      (∫ L in Ioi (0:ℝ), L*(deriv (compressedPort S.dynamics c) L)^2) =
      ∫ L in Ioi (0:ℝ), L*(deriv (dressedFiniteKernel P.p P.mass) L)^2 := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro L hL
    have he : compressedPort S.dynamics c =ᶠ[𝓝 L] dressedFiniteKernel P.p P.mass := by
      filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hL)] with t ht
      exact loaded_spectral_port S c t c.property (mem_Ioi.mp ht).le
    dsimp only
    rw [he.deriv_eq]
  rw [hEq]
  unfold actualFixedPairCoefficient
  simp only [Nat.factorial_one,Nat.cast_one,div_one]
  rw [finite_pair_radial_slope_matches_feynman _ _ (loadedPort S c c.property).positive]
  exact pairTimeMoment_one_feynman _ δ hd (loaded_gap S c δ c.property hg)

theorem actualFixedPair_right_slope_radial (S : SpectralPort ι) (c : Ici (0:ℝ))
    (d : ℝ) (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) :
    let R := (loadedFixedMeasure S c d c.property hd hg).response
    Tendsto (fun z => (R z-R 0)/z) (𝓝[>] (0:ℝ))
      (𝓝 (-(∫ L in Ioi (0:ℝ), L*(deriv (compressedPort S.dynamics c) L)^2))) := by
  intro R
  let A := actualFixedPairCoefficient S c
  have h0 := (actual_fixed_pair_pole_series S d 0 hd hg ⟨le_rfl,hd⟩ c).1
  have hA : A 0=R 0 := by
    change HasSum (fun n => (-(0:ℝ))^n * A n) (R 0) at h0
    rw [← h0.tsum_eq,tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  have H := normalized_first_response_coefficient A (fun z => z*R z) d hd (by
    intro z hz
    have hs := (actual_fixed_pair_pole_series S d z hd hg ⟨hz.1.le,hz.2⟩ c).1
    have e : z*R z/z=R z := by field_simp [hz.1.ne']
    rw [e]
    exact hs)
  have hA1 : A 1 = ∫ L in Ioi (0:ℝ), L*(deriv (compressedPort S.dynamics c) L)^2 :=
    actualFixedPairCoefficient_radial S c d hd hg
  rw [hA,hA1] at H
  refine H.congr' ?_
  have hp₀ : ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  filter_upwards [hp₀] with z hz
  have hp : 0<z := hz
  have e : z*R z/z=R z := by field_simp [hp.ne']
  exact congrArg (fun x : ℝ => (x-R 0)/z) e

#print axioms actualFixedPair_right_slope_radial

#print axioms pairTimeMoment_one_feynman
#print axioms actualFixedPairCoefficient_radial
end
end SAQG.Full.Dynamics
