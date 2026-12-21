import Foundation.PlanarFourier
import Foundation.MultiplierOperator
import Foundation.PhysicalContactSpectrum

/-! Resolvent on the **full** planar Hilbert space with all angle
fibres retained. The frequency graph is not the scalar cyclic model. -/
set_option autoImplicit false
namespace SAQG.Foundation.PlanarResolvent
open MeasureTheory Filter Set
open scoped ENNReal
open AreaHilbert LogPolar GaussianContact ContactAnalysis MarginalSpectrum
open FibreHilbert PlanarFourier PhysicalContactSpectrum MultiplierOperator LaplaceResolvent

local instance : SFinite angles := by unfold angles; infer_instance

noncomputable def planarGraph (b : ℝ×ℝ → ℂ) : Submodule ℂ (PlanarL2 × PlanarL2) :=
  (MultiplierOperator.graph (μ := cyl) b).comap
    (planeFourier.toLinearEquiv.toLinearMap.prodMap planeFourier.toLinearEquiv.toLinearMap)

theorem planarGraph_closed (b : ℝ×ℝ → ℝ) (hb : Measurable b) :
    IsClosed (planarGraph (fun p => (b p : ℂ)) : Set (PlanarL2 × PlanarL2)) := by
  exact (graph_isClosed (μ := cyl) b hb).preimage
    ((planeFourier.continuous.comp continuous_fst).prodMk
     (planeFourier.continuous.comp continuous_snd))

/-- The sign corresponds to L=-D/ℏ=+i∂u. The formal differential
identification is via the finite dilation intertwiner and generator
limit; this definition specifies the complete Fourier-side domain. -/
noncomputable def planarDilationGraph : Submodule ℂ (PlanarL2 × PlanarL2) :=
  planarGraph (fun p => ((-scale*p.1 : ℝ) : ℂ))

theorem planarDilationGraph_closed :
    IsClosed (planarDilationGraph : Set (PlanarL2 × PlanarL2)) := by
  exact planarGraph_closed _ (measurable_const.mul measurable_fst)

noncomputable def squareWeight (lam d : ℝ) (p : ℝ×ℝ) : ℝ := lam * (scale*p.1)^2 + d

theorem squareWeight_ge {lam d : ℝ} (hl : 0 ≤ lam) (p : ℝ×ℝ) :
    d ≤ squareWeight lam d p := le_add_of_nonneg_left (mul_nonneg hl (sq_nonneg _))

theorem squareWeight_continuous (lam d : ℝ) : Continuous (squareWeight lam d) := by
  unfold squareWeight
  fun_prop

theorem reciprocalBound {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) (p : ℝ×ℝ) :
    ‖((squareWeight lam d p : ℂ))⁻¹‖ ≤ d⁻¹ := by
  rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (hd.trans_le (squareWeight_ge hl p)).le]
  exact inv_anti₀ hd (squareWeight_ge hl p)

noncomputable def cylResolvent {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) :
    CylinderL2 →L[ℂ] CylinderL2 :=
  boundedMul (((Complex.continuous_ofReal.comp (squareWeight_continuous lam d)).measurable).inv)
    (reciprocalBound hl hd)

theorem cylResolvent_coe {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) (f : CylinderL2) :
    cylResolvent hl hd f =ᵐ[cyl] fun p => ((squareWeight lam d p : ℂ))⁻¹ * f p :=
  boundedMul_coe _ _ f

noncomputable def planarResolvent {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) (f : PlanarL2) : PlanarL2 :=
  planeFourier.symm (cylResolvent hl hd (planeFourier f))

theorem planarResolvent_is_inverse {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) (f g : PlanarL2) :
    (f,g) ∈ planarGraph (fun p => (squareWeight lam d p : ℂ)) ↔ f = planarResolvent hl hd g := by
  change (∀ᵐ p ∂cyl, planeFourier g p = (squareWeight lam d p : ℂ)*planeFourier f p) ↔ _
  have hn (p : ℝ×ℝ) : (squareWeight lam d p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hd.trans_le (squareWeight_ge hl p)).ne'
  constructor
  · intro h
    apply planeFourier.injective
    change planeFourier f = planeFourier (planeFourier.symm _)
    rw [planeFourier.apply_symm_apply]
    apply Lp.ext
    filter_upwards [h,cylResolvent_coe hl hd (planeFourier g)] with p hp hR
    rw [hR,hp,← mul_assoc,inv_mul_cancel₀ (hn p),one_mul]
  · intro h
    rw [h]
    change ∀ᵐ p ∂cyl,
      planeFourier g p = (squareWeight lam d p : ℂ)*planeFourier (planeFourier.symm _) p
    rw [planeFourier.apply_symm_apply]
    filter_upwards [cylResolvent_coe hl hd (planeFourier g)] with p hp
    rw [hp,← mul_assoc,mul_inv_cancel₀ (hn p),one_mul]

theorem cyl_pairing {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) (f : CylinderL2) :
    inner ℂ f (cylResolvent hl hd f) =
      Complex.ofReal (∫ p, ‖f p‖^2 / squareWeight lam d p ∂cyl) := by
  rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [cylResolvent_coe hl hd f] with p hp
  rw [hp, RCLike.inner_apply']
  change star (f p) * (((squareWeight lam d p : ℂ))⁻¹ * f p) =
    (‖f p‖^2 / squareWeight lam d p : ℝ)
  have he : star (f p)*f p = ((‖f p‖^2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
  calc
    _ = (star (f p)*f p)*((squareWeight lam d p : ℂ))⁻¹ := by ring
    _ = _ := by rw [he]; simp [div_eq_mul_inv]

noncomputable def planarPrepared {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) : PlanarL2 :=
  (complexGaussian_memLp hw a₁ a₂).toLp (fun p => (packet a₁ a₂ w p : ℂ))

theorem planarPrepared_chart {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) :
    logPolarUnitary (planarPrepared hw a₁ a₂) =
      (gaussianChart_L2 hw a₁ a₂).toLp (gaussianChart a₁ a₂ w) := by
  apply Lp.ext
  have hA := (complexGaussian_memLp hw a₁ a₂).coeFn_toLp
  filter_upwards [logPolar_rep (planarPrepared hw a₁ a₂),
    (gaussianChart_L2 hw a₁ a₂).coeFn_toLp, chart_pullback_ae hA] with p hB hC hD
  change logPolarLinear (planarPrepared hw a₁ a₂) p =
    (gaussianChart_L2 hw a₁ a₂).toLp (gaussianChart a₁ a₂ w) p
  rw [hB,hC]
  change (planarPrepared hw a₁ a₂) (chart p) =
    (packet a₁ a₂ w (chart p) : ℂ) at hD
  unfold gaussianChart halfDensity
  rw [hD]

theorem prepared_frequency_exact {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) :
    planeFourier (planarPrepared hw a₁ a₂) =ᵐ[cyl] sliceFourier (gaussianChart a₁ a₂ w) := by
  change cylinderFourier (logPolarUnitary (planarPrepared hw a₁ a₂)) =ᵐ[cyl] _
  rw [planarPrepared_chart]
  exact cylinderFourier_L1_slices (gaussianChart_measurable a₁ a₂ w) (gaussianChart_L2 hw a₁ a₂)
    (Eventually.of_forall (AngularFourier.gaussian_radial_L1 hw a₁ a₂))

theorem physical_norm_div_cyl_to_line {lam d w : ℝ}
    (hl : 0 ≤ lam) (hd : 0 < d) (hw : 0 < w) (a₁ a₂ : ℝ) :
    (∫ p, ‖sliceFourier (gaussianChart a₁ a₂ w) p‖^2 / squareWeight lam d p ∂cyl) =
      ∫ k, angularDensity a₁ a₂ w k / (lam*k^2+d) := by
  let f := gaussianChart a₁ a₂ w
  let Q : ℝ×ℝ → ℝ := fun p => ‖sliceFourier f p‖^2 / squareWeight lam d p
  have hQ : Integrable Q cyl := by
    have hG := sliceFourier_sq_integrable (gaussianChart_measurable a₁ a₂ w)
      (AngularFourier.gaussian_radial_L1 hw a₁ a₂) (gaussianChart_L2 hw a₁ a₂)
    apply (hG.const_mul d⁻¹).mono' ?_ ?_
    · exact (((sliceFourier_measurable (gaussianChart_measurable a₁ a₂ w)).norm.pow_const 2).div
        (squareWeight_continuous lam d).measurable).aestronglyMeasurable
    · exact Eventually.of_forall (fun p => by
        have hp := hd.trans_le (squareWeight_ge hl p)
        have hle := inv_anti₀ hd (squareWeight_ge hl p)
        unfold Q
        rw [div_eq_mul_inv,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.2 hp.le)),mul_comm]
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  let C : ℝ → ℝ := fun k => density f (scale⁻¹*k)/(lam*k^2+d)
  calc
    _ = ∫ ω, ∫ θ, Q (ω,θ) ∂angles := integral_prod _ hQ
    _ = ∫ ω, C (scale*ω) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun ω => by
        change (∫ θ, ‖sliceFourier f (ω,θ)‖^2 / (lam*(scale*ω)^2+d) ∂angles) =
          density f (scale⁻¹*(scale*ω))/(lam*(scale*ω)^2+d)
        rw [integral_div, ← mul_assoc, inv_mul_cancel₀ scale_pos.ne', one_mul]
        rfl)
    _ = scale⁻¹ * ∫ k, C k := integral_frequency_rescale scale_pos C
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun k => by unfold C angularDensity; ring)

theorem exact_planar_resolvent_kernel {lam d w : ℝ}
    (hl : 0 < lam) (hd : 0 < d) (hw : 0 < w) (a₁ a₂ : ℝ) :
    inner ℂ (planarPrepared hw a₁ a₂) (planarResolvent hl.le hd (planarPrepared hw a₁ a₂)) =
      (physicalGapKernel lam d (a₁^2+a₂^2) w : ℂ) := by
  rw [← planeFourier.inner_map_map]
  unfold planarResolvent
  rw [planeFourier.apply_symm_apply,cyl_pairing hl.le hd]
  rw [Complex.ofReal_inj]
  calc
    (∫ p, ‖planeFourier (planarPrepared hw a₁ a₂) p‖^2 / squareWeight lam d p ∂cyl)
      = ∫ p, ‖sliceFourier (gaussianChart a₁ a₂ w) p‖^2 / squareWeight lam d p ∂cyl := by
      apply integral_congr_ae
      filter_upwards [prepared_frequency_exact hw a₁ a₂] with p hp
      rw [hp]
    _ = ∫ k, angularDensity a₁ a₂ w k / (lam*k^2+d) := physical_norm_div_cyl_to_line hl.le hd hw a₁ a₂
    _ = _ := by
      let b := Real.sqrt (d/lam)
      have hb : 0 < b := Real.sqrt_pos.2 (div_pos hd hl)
      have he : lam*b^2 = d := by
        dsimp [b]
        rw [Real.sq_sqrt (div_nonneg hd.le hl.le),mul_comm lam,div_mul_cancel₀ _ hl.ne']
      have hs := frequency_density_resolvent_formula hl hb hw a₁ a₂ _
        (angularDensity_integrable hw a₁ a₂) (angularDensity_correlation hw a₁ a₂)
      unfold physicalGapKernel
      simpa only [he] using hs

noncomputable abbrev ShiftedPlanarDomain (lam d : ℝ) :=
  planarGraph (fun p => (squareWeight lam d p : ℂ))

noncomputable def planarInput (lam d : ℝ) : ShiftedPlanarDomain lam d →ₗ[ℂ] PlanarL2 :=
  (LinearMap.fst ℂ _ _).comp (ShiftedPlanarDomain lam d).subtype

noncomputable def planarImage (lam d : ℝ) : ShiftedPlanarDomain lam d →ₗ[ℂ] PlanarL2 :=
  (LinearMap.snd ℂ _ _).comp (ShiftedPlanarDomain lam d).subtype

theorem planarImage_bijective {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) :
    Function.Bijective (planarImage lam d) := by
  constructor
  · intro x y h
    have hx := (planarResolvent_is_inverse hl hd x.val.1 x.val.2).1 x.property
    have hy := (planarResolvent_is_inverse hl hd y.val.1 y.val.2).1 y.property
    change x.val.2 = y.val.2 at h
    exact Subtype.ext (Prod.ext (hx.trans ((congrArg (planarResolvent hl hd) h).trans hy.symm)) h)
  · intro g
    exact ⟨⟨⟨planarResolvent hl hd g,g⟩,(planarResolvent_is_inverse hl hd _ _).2 rfl⟩,rfl⟩

noncomputable def planarShiftedEnergy {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) :
    ShiftedPlanarDomain lam d ≃ₗ[ℂ] PlanarL2 :=
  LinearEquiv.ofBijective (planarImage lam d) (planarImage_bijective hl hd)

theorem planarShiftedEnergy_inverse {lam d : ℝ} (hl : 0 ≤ lam) (hd : 0 < d) (g : PlanarL2) :
    planarInput lam d ((planarShiftedEnergy hl hd).symm g) = planarResolvent hl hd g := by
  let x := (planarShiftedEnergy hl hd).symm g
  have h := (planarResolvent_is_inverse hl hd x.val.1 x.val.2).1 x.property
  change planarInput lam d x = _
  change x.val.1 = _
  rw [h]
  congr 1
  exact (planarShiftedEnergy hl hd).apply_symm_apply g

theorem planarPrepared_nonzero {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) :
    planarPrepared hw a₁ a₂ ≠ 0 := by
  have he : ‖planarPrepared hw a₁ a₂‖^2 = 1 := by
    rw [lp_norm_sq, ← packet_normalized hw a₁ a₂]
    apply integral_congr_ae
    filter_upwards [(complexGaussian_memLp hw a₁ a₂).coeFn_toLp] with p hp
    change ‖(complexGaussian_memLp hw a₁ a₂).toLp _ p‖^2 = _
    rw [hp,Complex.norm_real,Real.norm_of_nonneg (by unfold packet; positivity)]
  intro h
  rw [h, norm_zero] at he
  norm_num at he

/-- Rank-one preparation on the entire plane, not on an effective
one-dimensional substitute: the manuscript's equation now follows
from its actual maximal shifted product-frequency domain. -/
theorem exact_planar_contact_eigen_iff {lam d w : ℝ}
    (hl : 0 < lam) (hd : 0 < d) (hw : 0 < w) (a₁ a₂ J : ℝ) :
    (∃ ψ : ShiftedPlanarDomain lam d, ψ ≠ 0 ∧ planarImage lam d ψ =
      (J : ℂ) • InnerProductSpace.rankOne ℂ (planarPrepared hw a₁ a₂) (planarPrepared hw a₁ a₂)
        (planarInput lam d ψ)) ↔ 1 = J * physicalGapKernel lam d (a₁^2+a₂^2) w := by
  apply hilbert_eigen_from_kernel_identity (planarShiftedEnergy hl.le hd) (planarInput lam d)
    (planarPrepared hw a₁ a₂) lam d (a₁^2+a₂^2) w J (planarPrepared_nonzero hw a₁ a₂)
  rw [planarShiftedEnergy_inverse]
  exact exact_planar_resolvent_kernel hl hd hw a₁ a₂

end SAQG.Foundation.PlanarResolvent
