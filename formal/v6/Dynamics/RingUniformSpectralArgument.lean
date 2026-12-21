import Dynamics.RingUniformMode

/-! Literal t = ω² form of len:j, after the exact same-support
frequency integral and square-root work have been identified. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum SAQG.Causal
namespace SAQG.Full.Dynamics

theorem squareFrequency_integral (f : ℝ → ℝ)
    (hi : Integrable (fun w : ℝ => f (w^2))) :
    (∫ w : ℝ, f (w^2)) = ∫ t, t^(-(1/2):ℝ)*f t ∂ringTime := by
  have he : (∫ w in Iic (0:ℝ), f (w^2)) = ∫ w in Ioi (0:ℝ), f (w^2) := by
    calc
      _ = ∫ w in Ioi (0:ℝ), f ((-w)^2) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi (0:ℝ) (fun w => f (w^2))).symm
      _ = _ := setIntegral_congr_fun measurableSet_Ioi (fun w _ => by rw [neg_sq])
  have H := integral_comp_rpow_Ioi_of_pos (g:=fun w : ℝ => f (w^2))
    (p:=(1/2:ℝ)) (by norm_num)
  have H' : (1/2)*(∫ t, t^(-(1/2):ℝ)*f t ∂ringTime) = ∫ w in Ioi (0:ℝ), f (w^2) := by
    rw [← integral_const_mul,← H]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [← Real.sqrt_eq_rpow,Real.sq_sqrt ht.le,smul_eq_mul,
      show (1/2:ℝ)-1 = -(1/2) by norm_num]
    ring
  rw [← integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hi,compl_Ioi,he,← H']
  ring

/-- Literal manuscript len:j in its spectral variable t, with the
rectangular loads and original signed square-root mode fixed. -/
theorem loadedUniformMode_resolvent_square
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SpectralPort ι)
    (x a b θ l δ : ℝ) (n : ℤ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    axialSqrtMode S x a b (ringMomentum θ l n) =
      (4*Real.pi)⁻¹ * ∫ q, ∫ t,
        t^(-(1/2):ℝ)*(compressedPort S.dynamics (x+q.1+q.2)
          (ringMomentum θ l n^2+t))^2 ∂ringTime ∂exposureMeasure a b := by
  have H := loadedUniformMode_eq_square_root S x a b θ l δ n hx ha hb hd hg
  have he :
      (∫ q, loadedRingProbeMode S (x+q.1+q.2) θ l 0 0 n ∂exposureMeasure a b) =
        ∫ q, ∫ t, t^(-(1/2):ℝ)*(compressedPort S.dynamics (x+q.1+q.2)
          (ringMomentum θ l n^2+t))^2 ∂ringTime ∂exposureMeasure a b := by
    apply integral_congr_ae
    filter_upwards [exposure_support_inner a b] with q hq
    let c := x+q.1+q.2
    let f := fun t : ℝ => (compressedPort S.dynamics c (ringMomentum θ l n^2+t))^2
    have hc : 0 ≤ c := by unfold c; linarith [hq.1.1,hq.2.1]
    have ei (w : ℝ) : loadedRingProbeBody S c θ l 0 0 n w = f (w^2) := by
      unfold loadedRingProbeBody f
      simp only [add_zero,pow_two]
      congr 2 <;> ring
    have hi : Integrable (fun w : ℝ => f (w^2)) :=
      (loadedRingProbeBody_integrable S c θ l 0 δ 0 n hc hd hg).congr (ae_of_all _ ei)
    change (∫ w, loadedRingProbeBody S c θ l 0 0 n w) = _
    simp_rw [ei]
    exact squareFrequency_integral f hi
  rw [← he,H,← mul_assoc,inv_mul_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero),one_mul]

#print axioms loadedUniformMode_resolvent_square
end SAQG.Full.Dynamics
