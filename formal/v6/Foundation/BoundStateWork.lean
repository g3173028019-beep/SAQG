import Foundation.CanonicalBoundRoot
import Foundation.SlipDerivative

/-! Exact work coefficients for the prepared full-plane contact state
(§4.3), including the distinction between absolute and threshold-relative
energy. No finite-dimensional substitute or chosen overlap slope. -/
set_option autoImplicit false
namespace SAQG.Foundation.BoundStateWork
open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate Topology
open AreaHilbert LogPolar FibreHilbert PlanarFourier PlanarResolvent
open PlanarSelfAdjoint CanonicalContact CanonicalBoundRoot ContactAnalysis
open PhysicalContactSpectrum

local instance : SFinite angles := by unfold angles; infer_instance

noncomputable def fiberPair (lam d : ℝ) (f : CylinderL2) : ℝ :=
  ∫ p, ‖f p‖^2 * (squareWeight lam d p)⁻¹ ∂cyl

theorem fiberPair_hasDerivAt {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) (f : CylinderL2) :
    HasDerivAt (fun z => fiberPair lam z f) (-‖cylResolvent hl hd f‖^2) d := by
  let N : ℝ×ℝ → ℝ := fun p => ‖f p‖^2
  let c : ℝ := d/2
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : c < d := by dsimp [c]; linarith
  have hN : Integrable N cyl :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  let G : ℝ → ℝ×ℝ → ℝ := fun z p => N p * (squareWeight lam z p)⁻¹
  let G' : ℝ → ℝ×ℝ → ℝ := fun z p => -(N p * ((squareWeight lam z p)^2)⁻¹)
  have hGm (z : ℝ) : AEStronglyMeasurable (G z) cyl :=
    hN.aestronglyMeasurable.mul (squareWeight_continuous lam z).measurable.inv.aestronglyMeasurable
  have hG'm : AEStronglyMeasurable (G' d) cyl :=
    (hN.aestronglyMeasurable.mul
      ((squareWeight_continuous lam d).measurable.pow_const 2).inv.aestronglyMeasurable).neg
  have hGi : Integrable (G d) cyl := by
    apply (hN.mul_const d⁻¹).mono' (hGm d)
    filter_upwards with p
    have hW := squareWeight_ge hl (d := d) p
    change ‖N p * (squareWeight lam d p)⁻¹‖ ≤ N p * d⁻¹
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (hd.trans_le hW).le))]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hd hW) (sq_nonneg _)
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := G') (s := Ioi c) (Ioi_mem_nhds hc')
    (Eventually.of_forall hGm) hGi hG'm (bound := fun p => N p * (c^2)⁻¹) ?_
    (hN.mul_const (c^2)⁻¹) ?_).2
  · have he : (∫ p, G' d p ∂cyl) = -‖cylResolvent hl hd f‖^2 := by
      rw [lp_norm_sq, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [cylResolvent_coe hl hd f] with p hp
      change -(N p * ((squareWeight lam d p)^2)⁻¹) = -‖cylResolvent hl hd f p‖^2
      rw [hp,norm_mul,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg (hd.trans_le (squareWeight_ge hl p)).le, mul_pow, inv_pow]
      unfold N
      ring
    rw [he] at hD
    exact hD
  · filter_upwards with p
    intro z hz
    have hW : c ≤ squareWeight lam z p := (show c < z from hz).le.trans (squareWeight_ge hl p)
    change ‖-(N p * ((squareWeight lam z p)^2)⁻¹)‖ ≤ N p * (c^2)⁻¹
    rw [Real.norm_eq_abs,abs_neg,abs_of_nonneg
      (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (sq_nonneg _)))]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact inv_anti₀ (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hW 2)
  · filter_upwards with p
    intro z hz
    have hW : 0 < squareWeight lam z p := hc.trans_le
      ((show c < z from hz).le.trans (squareWeight_ge hl p))
    have hd' : HasDerivAt (fun r => squareWeight lam r p) 1 z := by
      simpa [squareWeight,add_comm] using (hasDerivAt_id z).add_const (lam*(scale*p.1)^2)
    have hI := (hasDerivAt_inv hW.ne').comp z hd'
    simpa [G,G',Function.comp_def,squareWeight] using hI.const_mul (N p)

theorem planarResolvent_fourier {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) (f : PlanarL2) :
    planeFourier (planarResolvent hl hd f) = cylResolvent hl hd (planeFourier f) :=
  planeFourier.apply_symm_apply _

theorem planarResolvent_norm {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) (f : PlanarL2) :
    ‖planarResolvent hl hd f‖ = ‖cylResolvent hl hd (planeFourier f)‖ := by
  rw [← planarResolvent_fourier, planeFourier.norm_map]

theorem exact_gap_derivative_is_resolvent_norm {w lam d : ℝ} (hw : 0 < w)
    (hl : 0 < lam) (hd : 0 < d) (a₁ a₂ : ℝ) :
    HasDerivAt (fun z => physicalGapKernel lam z (a₁^2+a₂^2) w)
      (-‖planarResolvent hl.le hd (planarPrepared hw a₁ a₂)‖^2) d := by
  let Ω := planarPrepared hw a₁ a₂
  have he : (fun z => physicalGapKernel lam z (a₁^2+a₂^2) w) =ᶠ[𝓝 d]
      (fun z => fiberPair lam z (planeFourier Ω)) := by
    filter_upwards [Ioi_mem_nhds hd] with z hz
    have h : inner ℂ Ω (planarResolvent hl.le hz Ω) =
        (physicalGapKernel lam z (a₁^2+a₂^2) w : ℂ) := exact_planar_resolvent_kernel hl hz hw a₁ a₂
    rw [← planeFourier.inner_map_map, planarResolvent_fourier, cyl_pairing hl.le hz] at h
    change Complex.ofReal (∫ p, ‖planeFourier Ω p‖^2 / squareWeight lam z p ∂cyl) = _ at h
    exact (Complex.ofReal_injective h).symm.trans (by simp [fiberPair,div_eq_mul_inv])
  rw [planarResolvent_norm]
  exact (fiberPair_hasDerivAt hl.le hd (planeFourier Ω)).congr_of_eventuallyEq he

theorem planarResolvent_nonzero {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d)
    {f : PlanarL2} (hf : f ≠ 0) : planarResolvent hl hd f ≠ 0 := by
  intro h
  have hg := (planarResolvent_is_inverse hl hd _ f).mpr h.symm
  exact hf (planarGraph_real_single _ (0,f) hg rfl)

theorem squareWeight_ae_ne {lam d : ℝ} (hl : 0 < lam) (a : ℝ) :
    ∀ᵐ p ∂cyl, squareWeight lam d p ≠ a := by
  let r := Real.sqrt ((a-d)/lam)
  have hs := scale_pos.ne'
  have ha (y : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ y := by
    rw [ae_iff]
    simp
  have hQ : QuasiMeasurePreserving Prod.fst cyl (volume : Measure ℝ) :=
    Measure.quasiMeasurePreserving_fst
  filter_upwards [hQ.tendsto_ae (ha (r/scale)),hQ.tendsto_ae (ha (-r/scale))] with p h₁ h₂
  intro h
  change lam*(scale*p.1)^2+d = a at h
  have hz : (scale*p.1)^2 = (a-d)/lam := by
    apply (eq_div_iff hl.ne').2
    linarith
  have hb : (scale*p.1)^2 = r^2 := hz.trans (Real.sq_sqrt (by rw [← hz]; positivity)).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with hh|hh
  · apply h₁
    apply (eq_div_iff hs).2
    linarith
  · apply h₂
    apply (eq_div_iff hs).2
    linarith

theorem planarResolvent_not_real_multiple {lam d c : ℝ} (hl : 0 < lam) (hd : 0 < d)
    {f : PlanarL2} (hf : f ≠ 0) :
    planarResolvent hl.le hd f ≠ (c : ℂ) • f := by
  intro h
  have he : planeFourier f = 0 := by
    have hh := congrArg planeFourier h
    rw [planarResolvent_fourier,map_smul] at hh
    apply Lp.ext
    filter_upwards [cylResolvent_coe hl.le hd (planeFourier f),Lp.coeFn_smul (c : ℂ) (planeFourier f),
      squareWeight_ae_ne (d := d) hl c⁻¹,Lp.coeFn_zero ℂ 2 cyl] with p hR hs hp hz
    rw [hz]
    have hco := congrArg (fun x : CylinderL2 => x p) hh
    rw [hR,hs] at hco
    change ((squareWeight lam d p : ℂ))⁻¹ * planeFourier f p = (c : ℂ)*planeFourier f p at hco
    by_contra hn
    have hB := mul_right_cancel₀ hn hco
    have hK : (squareWeight lam d p)⁻¹ = c := Complex.ofReal_injective (by exact_mod_cast hB)
    apply hp
    rw [← hK,inv_inv]
  exact hf (planeFourier.injective (he.trans (map_zero planeFourier).symm))

end SAQG.Foundation.BoundStateWork
