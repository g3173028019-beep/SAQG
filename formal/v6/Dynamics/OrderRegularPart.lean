import Dynamics.OrderFullExposureSeries
import Dynamics.MixedPairResidue
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Final Gaussian optical comparison in §20 (5981–5986).
The analytic functions here are the convergent coefficient series on
their own disks, not assertions about the full quantum continuation. -/
noncomputable section
open Filter Set Topology MeasureTheory SAQG.Quantum
open SAQG.Full.Dynamics.ComplianceCone
open scoped ENNReal
namespace SAQG.Full.Dynamics

private def alternatingFormal (C : ℕ→ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  .ofScalars ℝ (fun n => (-1:ℝ)^n*C n)

private theorem alternatingFormal_apply (C : ℕ→ℝ) (z : ℝ) (n : ℕ) :
    alternatingFormal C n (fun _=>z)=(-z)^n*C n := by
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  simp only [alternatingFormal,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul]
  rw [show -z=(-1)*z by ring,mul_pow]
  ring

private theorem alternatingFormal_radius_positive (C : ℕ→ℝ) (r : ℝ) (hr : 0<r)
    (hC : Summable (fun n=> (-r)^n*C n)) : 0<(alternatingFormal C).radius := by
  have h' : Summable (fun n => alternatingFormal C n (fun _=>r)) := by
    simpa only [alternatingFormal_apply] using hC
  have he (n : ℕ) : ‖alternatingFormal C n (fun _=>r)‖ =
      ‖alternatingFormal C n‖ * (‖r‖₊:ℝ)^n := by
    rw [alternatingFormal_apply,alternatingFormal,FormalMultilinearSeries.ofScalars_norm]
    simp [norm_mul,norm_pow,mul_comm]
  have ht : Tendsto (fun n => ‖alternatingFormal C n‖ * (‖r‖₊:ℝ)^n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,he,norm_zero] using tendsto_norm.comp h'.tendsto_atTop_zero
  have H := (alternatingFormal C).le_radius_of_tendsto ht
  have hr' : (0:ℝ≥0∞)<‖r‖₊ := ENNReal.coe_pos.mpr (nnNorm_pos.mpr hr.ne')
  exact hr'.trans_le H

private theorem alternatingFormal_zero (C : ℕ→ℝ) : (alternatingFormal C).sum 0=C 0 := by
  unfold FormalMultilinearSeries.sum
  simp_rw [alternatingFormal_apply]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

private theorem alternatingFormal_slope (C : ℕ→ℝ) (r : ℝ) (hr : 0<r)
    (hC : Summable (fun n=> (-r)^n*C n)) :
    HasDerivAt (alternatingFormal C).sum (-C 1) 0 := by
  have hR := alternatingFormal_radius_positive C r hr hC
  have H := ((alternatingFormal C).hasFPowerSeriesOnBall hR).hasFPowerSeriesAt.hasDerivAt
  simpa only [alternatingFormal_apply,pow_one,neg_one_mul] using H

private theorem same_series_near_right (C : ℕ→ℝ) (K : ℝ→ℝ) (r : ℝ) (hr : 0<r)
    (h : ∀ z∈Ioo (0:ℝ) r, HasSum (fun n=> (-z)^n*C n) (K z/z)) :
    (fun z=>K z/z) =ᶠ[𝓝[>] (0:ℝ)] (alternatingFormal C).sum := by
  have hlt : ∀ᶠ z in 𝓝 (0:ℝ), z<r := Iio_mem_nhds hr
  have hlt' : ∀ᶠ z in 𝓝[>] (0:ℝ), z<r := hlt.filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ z in 𝓝[>] (0:ℝ), z∈Ioi (0:ℝ) := self_mem_nhdsWithin
  filter_upwards [hlt',hp] with z hz hr'
  unfold FormalMultilinearSeries.sum
  simp_rw [alternatingFormal_apply]
  exact (h z ⟨hr',hz⟩).tsum_eq.symm

theorem normalized_first_response_coefficient (C : ℕ→ℝ) (K : ℝ→ℝ) (r : ℝ) (hr : 0<r)
    (h : ∀ z∈Ioo (0:ℝ) r, HasSum (fun n=> (-z)^n*C n) (K z/z)) :
    Tendsto (fun z => (K z/z-C 0)/z) (𝓝[>] (0:ℝ)) (𝓝 (-C 1)) := by
  have hm : r/2∈Ioo (0:ℝ) r := ⟨by positivity,by linarith⟩
  have hh := (alternatingFormal_slope C (r/2) hm.1 (h _ hm).summable).tendsto_slope_zero_right
  have he : Tendsto (fun z => ((alternatingFormal C).sum z-C 0)/z) (𝓝[>] (0:ℝ)) (𝓝 (-C 1)) := by
    simpa only [zero_add,smul_eq_mul,alternatingFormal_zero,inv_mul_eq_div] using hh
  exact he.congr' ((same_series_near_right C K r hr h).symm.mono (fun z hz=>by rw [hz]))

/-- In the convention K=Fz+2γz²+..., the first source moment is −2γ. -/
theorem first_moment_matches_optical_gamma (C : ℕ→ℝ) (K : ℝ→ℝ) (γ r : ℝ) (hr : 0<r)
    (h : ∀ z∈Ioo (0:ℝ) r, HasSum (fun n=> (-z)^n*C n) (K z/z))
    (hγ : Tendsto (fun z => (K z/z-C 0)/z) (𝓝[>] (0:ℝ)) (𝓝 (2*γ))) :
    C 1= -2*γ := by
  have e := tendsto_nhds_unique (normalized_first_response_coefficient C K r hr h) hγ
  linarith

/-- The common massless Gaussian pole cancels in a two-control
comparison, leaving exactly the difference of first moments over F². -/
theorem matched_regular_part_difference (A B : ℕ→ℝ) (K L : ℝ→ℝ)
    (F r : ℝ) (hF : 0<F) (hr : 0<r) (hA₀ : A 0=F) (hB₀ : B 0=F)
    (hA : ∀ z∈Ioo (0:ℝ) r, HasSum (fun n=> (-z)^n*A n) (K z/z))
    (hB : ∀ z∈Ioo (0:ℝ) r, HasSum (fun n=> (-z)^n*B n) (L z/z)) :
    Tendsto (fun z => (K z)⁻¹-(L z)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 ((A 1-B 1)/F^2)) := by
  let p := (alternatingFormal A).sum
  let q := (alternatingFormal B).sum
  have hm : r/2∈Ioo (0:ℝ) r := ⟨by positivity,by linarith⟩
  have hp₀ : p 0=F := (alternatingFormal_zero A).trans hA₀
  have hq₀ : q 0=F := (alternatingFormal_zero B).trans hB₀
  have hpD : HasDerivAt p (-A 1) 0 := alternatingFormal_slope A (r/2) hm.1 (hA _ hm).summable
  have hqD : HasDerivAt q (-B 1) 0 := alternatingFormal_slope B (r/2) hm.1 (hB _ hm).summable
  have hpT : Tendsto p (𝓝[>] (0:ℝ)) (𝓝 F) := by
    rw [← hp₀]
    exact hpD.continuousAt.continuousWithinAt
  have hqT : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 F) := by
    rw [← hq₀]
    exact hqD.continuousAt.continuousWithinAt
  have hNum : Tendsto (fun z => (q z-p z)/z) (𝓝[>] (0:ℝ)) (𝓝 (A 1-B 1)) := by
    have H := (hqD.sub hpD).tendsto_slope_zero_right
    simpa only [Pi.sub_apply,zero_add,hp₀,hq₀,sub_self,sub_zero,smul_eq_mul,inv_mul_eq_div,
      neg_sub_neg] using H
  have hDen : Tendsto (fun z => p z*q z) (𝓝[>] (0:ℝ)) (𝓝 (F^2)) := by
    simpa only [pow_two] using hpT.mul hqT
  have hL := hNum.div hDen (pow_ne_zero _ hF.ne')
  refine hL.congr' ?_
  filter_upwards [same_series_near_right A K r hr hA,same_series_near_right B L r hr hB,
    hpT.eventually (Ioi_mem_nhds hF),hqT.eventually (Ioi_mem_nhds hF),self_mem_nhdsWithin]
    with z hK hL hp hq hz
  change K z/z=p z at hK
  change L z/z=q z at hL
  have hz₀ : 0<z := hz
  have hp' : 0<p z := hp
  have hq' : 0<q z := hq
  change ((q z-p z)/z)/(p z*q z)=(K z)⁻¹-(L z)⁻¹
  have eK := (div_eq_iff hz₀.ne').1 hK
  have eL := (div_eq_iff hz₀.ne').1 hL
  rw [eK,eL]
  field_simp [hz₀.ne',hp'.ne',hq'.ne']
  <;> ring

theorem actual_compliance_rigid_regular_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SpectralPort ι) (M x a b d : ℝ) (hM : 0<M) (hx : 0<x)
    (ha : 0<a) (hb : 0<b) (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) (hs : baseVisibleSpread S) :
    let F := M*guideWorkJ S.dynamics x a b/(4*Real.pi)
    ∃! r : ℝ, x+guideF S.dynamics 0<r ∧ rectangleCompliance a b r=8*Real.pi*guideWorkJ S.dynamics x a b ∧
      Tendsto (fun z => (complianceExposureKernel S M x a b z)⁻¹-
          (bareMatchedRigidResponse M a b r z)⁻¹) (𝓝[>] (0:ℝ))
        (𝓝 ((measuredNuCoefficient S M x a b d hd hg 1-matchedRigidCoefficient M a b r 1)/F^2)) := by
  intro F
  obtain ⟨r,⟨hr,hR,_,_,hN₀,hR₀,_,hSeries⟩,_⟩ :=
    actual_full_gaussian_exposure_moment_chain S M x a b d hM hx ha hb hd hg hs
  have hphys := physical_pair_static_positive S x a b d hx.le ha hb hd hg
  rw [pair_zero_static S.dynamics x a b d hx.le ha.le hb.le hd (S.dynamics_gap d hg)] at hphys
  have hJ : 0<guideWorkJ S.dynamics x a b := by
    unfold guideWorkJ
    exact div_pos (pos_of_mul_pos_right hphys Real.pi_pos.le) (by positivity)
  have hF : 0<F := by unfold F; positivity
  obtain ⟨r₀,_,hU⟩ := real_measured_unique_rigid_control S.dynamics x a b d hx ha hb hd
    (S.dynamics_gap d hg) (measuredSpread_implies_visible_levels S hs)
  refine ⟨r,⟨hr,hR,?_⟩,fun t ht => (hU t ⟨ht.1,ht.2.1⟩).trans (hU r ⟨hr,hR⟩).symm⟩
  exact matched_regular_part_difference _ _ _ _ F _ hF (half_pos hd) hN₀ hR₀
    (fun z hz => (hSeries z hz).2.2.1) (fun z hz => (hSeries z hz).2.2.2)

#print axioms first_moment_matches_optical_gamma
#print axioms matched_regular_part_difference
#print axioms actual_compliance_rigid_regular_difference
end SAQG.Full.Dynamics
