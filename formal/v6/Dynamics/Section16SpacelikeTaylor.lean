import Dynamics.Section16FeynmanMoments
import Dynamics.GuideAbsoluteTest
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Two derivatives of the true once-subtracted Feynman spectral
profile. No unspecified interchange with the spectral integral is
used; the positive gap controls a two-sided neighborhood of zero. -/
namespace SAQG.Full.Dynamics.Section16SpacelikeTaylor
open MeasureTheory Set Filter Section16FeynmanMoments
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

local instance : IsFiniteMeasure parameterMeasure := by unfold parameterMeasure; infer_instance

def jetMoment (μ : Measure ℝ) (n k : ℕ) (z : ℝ) :=
  ∫ p : ℝ×ℝ, parameterFraction p.1^k*((p.2+parameterFraction p.1*z)⁻¹)^n
    ∂parameterMeasure.prod μ

def averagedResponse (μ : Measure ℝ) (z : ℝ) :=
  ∫ u, ∫ y, (y+parameterFraction u*z)⁻¹ ∂μ ∂parameterMeasure

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem feynman_prod_bounds (δ : ℝ) (hg : ∀ᵐ y ∂μ, δ≤y) :
    ∀ᵐ p ∂parameterMeasure.prod μ, (0≤parameterFraction p.1 ∧
      parameterFraction p.1≤1) ∧ δ≤p.2 := by
  exact ((Measure.quasiMeasurePreserving_fst (μ:=parameterMeasure) (ν:=μ)).ae
      parameter_fraction_ae_bounds).and ((Measure.quasiMeasurePreserving_snd (μ:=parameterMeasure) (ν:=μ)).ae hg)

private theorem positive_shift_bound (δ y v z : ℝ) (hd : 0<δ)
    (hv₀ : 0≤v) (hv₁ : v≤1) (hy : δ≤y) (hz : z∈Ioi (-δ/2)) :
    δ/2≤y+v*z := by
  have ht : -δ/2≤z := (mem_Ioi.1 hz).le
  have h₁ := mul_le_mul_of_nonneg_left ht hv₀
  have h₂ := mul_le_mul_of_nonpos_right hv₁ (show -δ/2≤0 by linarith)
  linarith only [hy,h₁,h₂,show v*(-δ/2)=(-δ/2)*v by ring,
    show 1*(-δ/2)=-δ/2 by ring]

private theorem momentIntegrand (δ z : ℝ) (n k : ℕ) (hd : 0<δ)
    (hg : ∀ᵐ y ∂μ, δ≤y) (hz : z∈Ioi (-δ/2)) :
    Integrable (fun p : ℝ×ℝ=>parameterFraction p.1^k*
        ((p.2+parameterFraction p.1*z)⁻¹)^n) (parameterMeasure.prod μ) := by
  refine (integrable_const (((δ/2)⁻¹)^n : ℝ)).mono' (by unfold parameterFraction; fun_prop) ?_
  filter_upwards [feynman_prod_bounds μ δ hg] with p hp
  have hB := positive_shift_bound δ p.2 (parameterFraction p.1) z hd hp.1.1 hp.1.2 hp.2 hz
  have hY := (show 0<δ/2 by positivity).trans_le hB
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp.1.1 _) (pow_nonneg (inv_nonneg.mpr hY.le) _))]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hp.1.1 hp.1.2) (by positivity)).trans
    (by rw [one_mul]; exact pow_le_pow_left₀ (inv_nonneg.mpr hY.le) (inv_anti₀ (by positivity) hB) n)

theorem jetMoment_derivative (δ z : ℝ) (n k : ℕ) (hd : 0<δ)
    (hg : ∀ᵐ y ∂μ, δ≤y) (hz : z∈Ioi (-δ/2)) :
    HasDerivAt (jetMoment μ n k) (-(n:ℝ)*jetMoment μ (n+1) (k+1) z) z := by
  let F := fun (z : ℝ) (p : ℝ×ℝ) => parameterFraction p.1^k*((p.2+parameterFraction p.1*z)⁻¹)^n
  let D := fun (z : ℝ) (p : ℝ×ℝ) => -(n:ℝ)*(parameterFraction p.1^(k+1)*
      ((p.2+parameterFraction p.1*z)⁻¹)^(n+1))
  have hF (z : ℝ) : Measurable (F z) := by unfold F parameterFraction; fun_prop
  have hD (z : ℝ) : Measurable (D z) := by unfold D parameterFraction; fun_prop
  have hC : ∀ᵐ p ∂parameterMeasure.prod μ, ∀ t∈Ioi (-δ/2),
      ‖D t p‖≤(n:ℝ)*((δ/2)⁻¹)^(n+1) := by
    filter_upwards [feynman_prod_bounds μ δ hg] with p hp
    intro t ht
    have hh := positive_shift_bound δ p.2 (parameterFraction p.1) t hd hp.1.1 hp.1.2 hp.2 ht
    have hpY := (show 0<δ/2 by positivity).trans_le hh
    have hA : 0≤parameterFraction p.1^(k+1)*((p.2+parameterFraction p.1*t)⁻¹)^(n+1) :=
      mul_nonneg (pow_nonneg hp.1.1 _) (pow_nonneg (inv_nonneg.mpr hpY.le) _)
    dsimp only [D]
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤(n:ℝ)),abs_of_nonneg hA]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hp.1.1 hp.1.2) (by positivity)).trans
      (by rw [one_mul]; exact pow_le_pow_left₀ (inv_nonneg.mpr hpY.le) (inv_anti₀ (by positivity) hh) (n+1))
  have hder : ∀ᵐ p ∂parameterMeasure.prod μ, ∀ t∈Ioi (-δ/2),
      HasDerivAt (fun z => F z p) (D t p) t := by
    filter_upwards [feynman_prod_bounds μ δ hg] with p hp
    intro t ht
    let v := parameterFraction p.1
    have H : 0<p.2+v*t := (show 0<δ/2 by positivity).trans_le
      (positive_shift_bound δ p.2 v t hd hp.1.1 hp.1.2 hp.2 ht)
    cases n with
    | zero => simpa [F,D] using hasDerivAt_const t (parameterFraction p.1^k)
    | succ n =>
      have H₁ : HasDerivAt (fun z=>p.2+v*z) v t := by
        simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul v).const_add p.2
      have H₂ := (((H₁.inv H.ne').pow (n+1)).const_mul (v^k))
      change HasDerivAt (fun z=>v^k*((p.2+v*z)⁻¹)^(n+1)) _ t
      convert H₂ using 1
      change -(↑(n+1):ℝ)*(v^(k+1)*(p.2+v*t)⁻¹^(n+1+1)) =
        v^k*(↑(n+1)*((p.2+v*t)⁻¹)^((n+1)-1)*(-v/(p.2+v*t)^2))
      have E : -v/(p.2+v*t)^2 = -v*((p.2+v*t)⁻¹)^2 := by rw [inv_pow,div_eq_mul_inv]
      rw [show (n+1)-1=n by omega,show n+1+1=n+2 by omega,
        pow_succ v k,pow_add _ n 2,E]
      ring
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=parameterMeasure.prod μ) (F:=F) (F':=D) (s:=Ioi (-δ/2))
    (bound:=fun _=>(n:ℝ)*((δ/2)⁻¹)^(n+1)) (Ioi_mem_nhds (mem_Ioi.1 hz))
    (.of_forall fun t=>(hF t).aestronglyMeasurable)
    (momentIntegrand μ δ z n k hd hg hz) (hD z).aestronglyMeasurable hC
    (integrable_const _) hder).2
  unfold D at H
  rw [integral_const_mul] at H
  exact H

theorem jetMoment_zero (n k : ℕ) :
    jetMoment μ n k 0 =
      (∫ u, parameterFraction u^k ∂parameterMeasure)*inverseGuideMoment μ n 0 := by
  simp only [jetMoment,mul_zero,add_zero,zero_add,inverseGuideMoment]
  exact integral_prod_mul (fun u : ℝ=>parameterFraction u^k) (fun y : ℝ=>(y⁻¹)^n)

theorem averaged_eq_jet (δ z : ℝ) (hd : 0<δ) (hg : ∀ᵐ y ∂μ, δ≤y)
    (hz : z∈Ioi (-δ/2)) :
    averagedResponse μ z=jetMoment μ 1 0 z := by
  have I := momentIntegrand μ δ z 1 0 hd hg hz
  simp only [pow_zero,one_mul,pow_one] at I
  simp only [averagedResponse,jetMoment,pow_zero,one_mul,pow_one]
  exact (integral_prod _ I).symm

theorem averaged_first (δ : ℝ) (hd : 0<δ) (hg : ∀ᵐ y ∂μ, δ≤y) :
    HasDerivAt (averagedResponse μ) (-(inverseGuideMoment μ 2 0)/6) 0 := by
  have H := jetMoment_derivative μ δ 0 1 0 hd hg (mem_Ioi.2 (by linarith))
  rw [jetMoment_zero μ 2 1] at H
  simp only [pow_one,parameter_fraction_first,Nat.cast_one] at H
  have hU : ∀ᶠ z : ℝ in 𝓝 (0:ℝ), z∈Ioi (-δ/2) :=
    Ioi_mem_nhds (div_neg_of_neg_of_pos (neg_neg_of_pos hd) (by norm_num : (0:ℝ)<2))
  have HH := H.congr_of_eventuallyEq (hU.mono
    (fun z hz=>(averaged_eq_jet μ δ z hd hg hz)))
  convert HH using 1
  ring

theorem averaged_second (δ : ℝ) (hd : 0<δ) (hg : ∀ᵐ y ∂μ, δ≤y) :
    HasDerivAt (deriv (averagedResponse μ)) (inverseGuideMoment μ 3 0/15) 0 := by
  have H := (jetMoment_derivative μ δ 0 2 1 hd hg (mem_Ioi.2 (by linarith))).const_mul (-1)
  rw [jetMoment_zero μ 3 2,parameter_fraction_second] at H
  have hU : ∀ᶠ z : ℝ in 𝓝 (0:ℝ), z∈Ioi (-δ/2) :=
    Ioi_mem_nhds (div_neg_of_neg_of_pos (neg_neg_of_pos hd) (by norm_num : (0:ℝ)<2))
  have HH := H.congr_of_eventuallyEq
    (hU.mono (fun z hz =>by
      have D := jetMoment_derivative μ δ z 1 0 hd hg hz
      have hU' : ∀ᶠ t : ℝ in 𝓝 z, t∈Ioi (-δ/2) := Ioi_mem_nhds (mem_Ioi.1 hz)
      have E := D.congr_of_eventuallyEq (hU'.mono
        (fun t ht => averaged_eq_jet μ δ t hd hg ht))
      simpa only [Nat.cast_one] using E.deriv))
  convert HH using 1
  ring

#print axioms jetMoment_derivative
#print axioms averaged_eq_jet
#print axioms averaged_first
#print axioms averaged_second
end
end SAQG.Full.Dynamics.Section16SpacelikeTaylor
