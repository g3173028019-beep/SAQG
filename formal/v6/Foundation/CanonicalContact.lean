import Foundation.PlanarSelfAdjoint
import Foundation.GeneratorSquare

/-! Exact domain and action of the manuscript's canonical planar
Hamiltonian, and physical bound-state condition with its energy offset. -/
set_option autoImplicit false
namespace SAQG.Foundation.CanonicalContact
open MeasureTheory Filter Set
open scoped ENNReal
open AreaHilbert LogPolar PlanarFourier PlanarResolvent
open MultiplierOperator PhysicalContactSpectrum GeneratorSquare PlanarSelfAdjoint
open ContactAnalysis

theorem real_planarGraph_scale_shift (m : ℝ×ℝ → ℝ) {lam E : ℝ}
    (hl : lam ≠ 0) (f g : PlanarL2) :
    (f,g) ∈ planarGraph (fun p => ((lam*m p+E : ℝ) : ℂ)) ↔
      ∃ h : PlanarL2, (f,h) ∈ planarGraph (fun p => (m p : ℂ)) ∧
        g = (lam : ℂ) • h + (E : ℂ) • f := by
  have hlc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  constructor
  · intro hfg
    let h := (lam : ℂ)⁻¹ • (g-(E : ℂ) • f)
    refine ⟨h,?_,?_⟩
    · change ∀ᵐ p ∂cyl, planeFourier g p = ((lam*m p+E : ℝ) : ℂ)*planeFourier f p at hfg
      change ∀ᵐ p ∂cyl, planeFourier h p = (m p : ℂ)*planeFourier f p
      simp only [h,map_smul,map_sub]
      filter_upwards [hfg,Lp.coeFn_smul ((lam : ℂ)⁻¹)
        (planeFourier g - (E : ℂ) • planeFourier f),
        Lp.coeFn_sub (planeFourier g) ((E : ℂ) • planeFourier f),
        Lp.coeFn_smul (E : ℂ) (planeFourier f)] with p hg ha hb hc
      rw [ha]
      change (lam : ℂ)⁻¹ * ((planeFourier g - (E : ℂ) • planeFourier f) p) = _
      rw [hb]
      change (lam : ℂ)⁻¹ * (planeFourier g p - ((E : ℂ) • planeFourier f) p) = _
      rw [hc,hg]
      push_cast
      change (lam : ℂ)⁻¹ * (((lam : ℂ)*(m p : ℂ)+(E : ℂ))*planeFourier f p -
        (E : ℂ)*planeFourier f p) = _
      field_simp
      ring
    · change g = (lam : ℂ) • ((lam : ℂ)⁻¹ • (g-(E : ℂ) • f)) + (E : ℂ) • f
      rw [smul_smul,mul_inv_cancel₀ hlc,one_smul,sub_add_cancel]
  · rintro ⟨h,hh,rfl⟩
    change ∀ᵐ p ∂cyl, planeFourier h p = (m p : ℂ)*planeFourier f p at hh
    change ∀ᵐ p ∂cyl, planeFourier ((lam : ℂ) • h + (E : ℂ) • f) p =
      ((lam*m p+E : ℝ) : ℂ)*planeFourier f p
    simp only [map_add,map_smul]
    filter_upwards [hh,Lp.coeFn_smul (lam : ℂ) (planeFourier h),
      Lp.coeFn_smul (E : ℂ) (planeFourier f),
      Lp.coeFn_add ((lam : ℂ) • planeFourier h) ((E : ℂ) • planeFourier f)] with p hp ha hb hc
    rw [hc]
    change ((lam : ℂ) • planeFourier h) p + ((E : ℂ) • planeFourier f) p = _
    rw [ha,hb]
    change (lam : ℂ) * planeFourier h p + (E : ℂ)*planeFourier f p = _
    rw [hp]
    push_cast
    ring

theorem canonicalHamiltonian_graph_exact {w lam : ℝ} (hw : 0 < w)
    (hl : lam ≠ 0) (a₁ a₂ E₀ J : ℝ) (f g : PlanarL2) :
    (f,g) ∈ canonicalHamiltonianGraph hw a₁ a₂ lam E₀ J ↔
      ∃ h k : PlanarL2, (f,h) ∈ planarDilationGraph ∧ (h,k) ∈ planarDilationGraph ∧
        g = (lam : ℂ) • k + ((E₀+J : ℝ) : ℂ) • f
          - (J : ℂ) • InnerProductSpace.rankOne ℂ (planarPrepared hw a₁ a₂)
            (planarPrepared hw a₁ a₂) f := by
  let Ω := planarPrepared hw a₁ a₂
  have hN : rankPerturbation J Ω f = -((J : ℂ) • InnerProductSpace.rankOne ℂ Ω Ω f) := by
    change (-(J : ℂ)) • InnerProductSpace.rankOne ℂ Ω Ω f = _
    rw [neg_smul]
  rw [canonicalHamiltonianGraph,perturbGraph_apply,canonicalSquareGraph]
  unfold squareWeight
  rw [real_planarGraph_scale_shift _ hl]
  change (∃ k : PlanarL2, (f,k) ∈ planarGraph _ ∧
    g-rankPerturbation J Ω f = _) ↔ _
  rw [hN]
  constructor
  · rintro ⟨k,hk,hg⟩
    obtain ⟨h,hh,hk'⟩ := (planar_dilation_square_graph f k).mp hk
    refine ⟨h,k,hh,hk',?_⟩
    simpa only [sub_eq_add_neg] using sub_eq_iff_eq_add.mp hg
  · rintro ⟨h,k,hh,hk,rfl⟩
    refine ⟨k,(planar_dilation_square_graph f k).mpr ⟨h,hh,hk⟩,?_⟩
    rw [sub_neg_eq_add,sub_add_cancel]

theorem canonical_preparation_normalized {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) :
    ‖planarPrepared hw a₁ a₂‖^2 = 1 := by
  rw [FibreHilbert.lp_norm_sq, ← GaussianContact.packet_normalized hw a₁ a₂]
  apply integral_congr_ae
  filter_upwards [(MarginalSpectrum.complexGaussian_memLp hw a₁ a₂).coeFn_toLp] with p hp
  change ‖(MarginalSpectrum.complexGaussian_memLp hw a₁ a₂).toLp _ p‖^2 = _
  rw [hp,Complex.norm_real,Real.norm_of_nonneg (by unfold GaussianContact.packet; positivity)]

theorem canonical_preparation_orthogonal_projector {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) :
    IsIdempotentElem (InnerProductSpace.rankOne ℂ (planarPrepared hw a₁ a₂) (planarPrepared hw a₁ a₂)) ∧
    IsSelfAdjoint (InnerProductSpace.rankOne ℂ (planarPrepared hw a₁ a₂) (planarPrepared hw a₁ a₂)) := by
  have hn : ‖planarPrepared hw a₁ a₂‖ = 1 :=
    (sq_eq_one_iff.mp (canonical_preparation_normalized hw a₁ a₂)).resolve_right
      (by linarith [norm_nonneg (planarPrepared hw a₁ a₂)])
  constructor
  · exact InnerProductSpace.isIdempotentElem_rankOne_self hn
  · change (InnerProductSpace.rankOne ℂ (planarPrepared hw a₁ a₂) (planarPrepared hw a₁ a₂)).adjoint = _
    exact InnerProductSpace.adjoint_rankOne _ _

end SAQG.Foundation.CanonicalContact
