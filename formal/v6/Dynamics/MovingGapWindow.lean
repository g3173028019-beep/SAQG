import Dynamics.MovingGapCharge
import Dynamics.Moments

/-! §21 `move:window`. The low-side mismatch is strictly larger
than the linear tangent prediction. Any positive completion keeping
all of the actual channels through a transfer cutoff has to pay from
the tail of that same measured spectrum. -/

noncomputable section
open Set Filter Topology MeasureTheory SAQG.Quantum
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_low_side_transfer_window (S : SpectralPort ι)
    (M x x₀ a b δ z C : ℝ) (hx : 0 < x) (hl : x < x₀)
    (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hz : 0 < z)
    (hkept : pairCM M * (mixedExposureShearMeasure S x a b δ hx.le hd hg).mu.real (Iic z) ≤
      M*guideWorkJ S.dynamics x₀ a b/(4*Real.pi))
    (htail : pairCM M * (mixedExposureShearMeasure S x a b δ hx.le hd hg).mu.real (Ioi z) ≤ C/z) :
    z < C / ((pairCM M * measuredGuideLoadMoment S.dynamics x₀ a b δ hd
      (S.dynamics_gap δ hg) 2)*(x₀-x)) := by
  let P := mixedExposureShearMeasure S x a b δ hx.le hd hg
  let F := fun t => M*guideWorkJ S.dynamics t a b/(4*Real.pi)
  let A := pairCM M * measuredGuideLoadMoment S.dynamics x₀ a b δ hd (S.dynamics_gap δ hg) 2
  let _ : IsFiniteMeasure P.mu := P.finite
  have hx₀ := hx.trans hl
  have H := actual_pair_inertia_strictConvex S.dynamics M a b δ hM ha hb hd (S.dynamics_gap δ hg)
  have hD : HasDerivAt F (-A) x₀ := by
    unfold F A
    convert actual_guide_positive_gap_derivative_exact S.dynamics M x₀ a b δ hx₀ ha hb hd
      (S.dynamics_gap δ hg) using 1
    ring
  have hsec := H.slope_lt_of_hasDerivAt hx hx₀ hl hD
  rw [slope_def_field] at hsec
  have lower : A*(x₀-x) < F x-F x₀ := by
    have ht := (div_lt_iff₀ (sub_pos.mpr hl)).1 hsec
    linarith
  have hA : 0 < A := by
    obtain ⟨d,hdn,hf⟩ := actual_guide_positive_gap_derivative S.dynamics M x₀ a b δ hM
      hx₀ ha hb hd (S.dynamics_gap δ hg)
    have hU := hD.deriv.symm.trans hf.deriv
    linarith
  have hmass : pairCM M * P.mu.real univ = F x := by
    unfold F P
    rw [mixed_exposure_mass_eq_guide S x a b δ hx.le ha.le hb.le hd hg]
    unfold pairCM
    field_simp [Real.pi_ne_zero]
    <;> ring
  have hsplit : P.mu.real (Iic z) + P.mu.real (Ioi z) = P.mu.real univ := by
    simpa only [compl_Iic] using measureReal_add_measureReal_compl (μ:=P.mu) (s:=Iic z) measurableSet_Iic
  have paired :
      pairCM M * P.mu.real (Iic z) + pairCM M * P.mu.real (Ioi z) = F x := by
    rw [← mul_add,hsplit,hmass]
  have upper : F x-F x₀ ≤ C/z := by
    change pairCM M * P.mu.real (Iic z) ≤ F x₀ at hkept
    change pairCM M * P.mu.real (Ioi z) ≤ C/z at htail
    linarith
  apply (lt_div_iff₀ (mul_pos hA (sub_pos.mpr hl))).2
  have hG := (lt_div_iff₀ hz).1 (lower.trans_le upper)
  linarith [mul_comm z (A*(x₀-x))]

#print axioms actual_low_side_transfer_window

end SAQG.Full.Dynamics
