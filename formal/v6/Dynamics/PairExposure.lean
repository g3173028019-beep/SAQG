import Dynamics.LoadedPair

/-! Exact rectangular load average of the fixed-exposure physical pair
response, on the same original finite measured support. The field of
responses is integrable as a consequence of Fubini; no assumption about
measurable individual eigenvectors is needed for this equality. This
module does not construct a single mixed spectral measure. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pair_integrable_all (P : Support ℝ) (x a b p δ : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) :
    Integrable (pairBody P x p) (responseMeasure a b) := by
  let C := 2+2*p^2/δ
  let w := fun q : PairVar => C * (magSq q.2+δ)⁻¹^2
  have hf : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  have hC : Integrable (fun _ : ℝ×ℝ => C) (exposureMeasure a b) := integrable_const _
  have hW : Integrable w (responseMeasure a b) := hC.mul_prod (window_integrable δ hd)
  have hM := measurable_compressed P
  have hMeas : Measurable (pairBody P x p) := by unfold pairBody magSq; fun_prop
  refine hW.mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [exposure_support a b] with q hq
  let c := x+q.1.1+q.1.2
  let k := q.2
  have hc : 0 ≤ c := by dsimp [c]; linarith [hq.1.1,hq.2.1]
  have h1 := compressedPort_bound P c (magSq k) δ hc (by unfold magSq; positivity) hd hg
  have h2 := compressedPort_bound P c (magSq (k.1+p,k.2)) δ hc
    (by unfold magSq; positivity) hd hg
  have h3 := h2.2.trans (translated_inv_bound k p δ hd)
  change ‖compressedPort P c (magSq k)*compressedPort P c (magSq (k.1+p,k.2))‖ ≤
    C*(magSq k+δ)⁻¹^2
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h1.1.le h2.1.le)]
  calc
    _ ≤ (magSq k+δ)⁻¹*(C*(magSq k+δ)⁻¹) :=
      mul_le_mul h1.2 h3 h2.1.le (by unfold magSq; positivity)
    _ = _ := by ring

def loadedExposureResponse (S : SpectralPort ι) (x δ z : ℝ) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (q : ℝ×ℝ) : ℝ :=
  if hc : 0 ≤ x+q.1+q.2 then (loadedFixedMeasure S (x+q.1+q.2) δ hc hd hg).response z else 0

/-- The frequency integral is the joined average over all physical loads,
including arbitrary external spacelike squared momentum z. -/
theorem loaded_exposure_response (S : SpectralPort ι) (M x a b δ z : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hz : 0 ≤ z) :
    pairKernelZ S.dynamics M x a b z =
      z*(M/(32*Real.pi^2)) *
        (∫ q, loadedExposureResponse S x δ z hd hg q ∂exposureMeasure a b) := by
  have hI := pair_integrable_all S.dynamics x a b (Real.sqrt z) δ hx hd (S.dynamics_gap δ hg)
  change Integrable (pairBody S.dynamics x (Real.sqrt z)) ((exposureMeasure a b).prod volume) at hI
  have hfin : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  unfold pairKernelZ pairIntegral responseMeasure
  rw [integral_prod _ hI]
  have hEq :
      (∫ q, ∫ k, pairBody S.dynamics x (Real.sqrt z) (q,k) ∂volume ∂exposureMeasure a b) =
        Real.pi * (∫ q, loadedExposureResponse S x δ z hd hg q ∂exposureMeasure a b) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [exposure_support_inner a b] with q hq
    have hc : 0 ≤ x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
    unfold loadedExposureResponse
    rw [dite_eq_left hc]
    have H := loadedFixed_euclidean_shear S (x+q.1+q.2) δ (Real.sqrt z) hc hd hg
    rwa [Real.sq_sqrt hz] at H
  rw [hEq]
  field_simp [Real.pi_ne_zero]

/-- The exact measured response field is integrable despite using a
pointwise mathematical choice of eigenbasis for constant exposure. -/
theorem loaded_exposure_response_integrable (S : SpectralPort ι) (x a b δ z : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hz : 0 ≤ z) :
    Integrable (loadedExposureResponse S x δ z hd hg) (exposureMeasure a b) := by
  have hI := pair_integrable_all S.dynamics x a b (Real.sqrt z) δ hx hd (S.dynamics_gap δ hg)
  change Integrable (pairBody S.dynamics x (Real.sqrt z)) ((exposureMeasure a b).prod volume) at hI
  have hfin : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  refine (hI.integral_prod_left.const_mul Real.pi⁻¹).congr ?_
  filter_upwards [exposure_support_inner a b] with q hq
  have hc : 0 ≤ x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
  change Real.pi⁻¹ * (∫ k, pairBody S.dynamics x (Real.sqrt z) (q,k)) =
    loadedExposureResponse S x δ z hd hg q
  unfold loadedExposureResponse
  rw [dite_eq_left hc]
  have H := loadedFixed_euclidean_shear S (x+q.1+q.2) δ (Real.sqrt z) hc hd hg
  rw [Real.sq_sqrt hz] at H
  change (∫ k, pairBody S.dynamics x (Real.sqrt z) (q,k)) = _ at H
  rw [H, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]

/-- The quotient written in dsp:pair is obtained at every strictly
positive Euclidean squared momentum. -/
theorem loaded_exposure_response_div (S : SpectralPort ι) (M x a b δ z : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hz : 0 < z) :
    pairKernelZ S.dynamics M x a b z/z =
      M/(32*Real.pi^2) *
        (∫ q, loadedExposureResponse S x δ z hd hg q ∂exposureMeasure a b) := by
  rw [loaded_exposure_response S M x a b δ z hx hd hg hz.le,
    mul_assoc, mul_div_cancel_left₀ _ hz.ne']

#print axioms pair_integrable_all
#print axioms loaded_exposure_response
#print axioms loaded_exposure_response_integrable
#print axioms loaded_exposure_response_div

end SAQG.Full.Dynamics
