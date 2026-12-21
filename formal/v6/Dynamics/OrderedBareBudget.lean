import Dynamics.OrderComplianceCalibration
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Under the manuscript's corrected bare compression, the same original
port spends strictly more at zero momentum than the dressed port. -/
namespace SAQG.Full.Dynamics
open Set Filter MeasureTheory SAQG.Quantum
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def barePortKernel (S : SpectralPort ι) (c L : ℝ) : ℝ :=
  S.beta L/(1+c*S.T L)

private theorem reduced_beta_bound (S : SpectralPort ι) (L d : ℝ)
    (hL : 0≤L) (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) :
    S.beta L ≤ (L+d)⁻¹ := by
  unfold SpectralPort.beta
  calc
    _ ≤ ∑ i, S.p i*(L+d)⁻¹ := by
      apply Finset.sum_le_sum
      intro i _
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (by linarith [hg i])) (S.p_nonneg i)
    _ = _ := by rw [← Finset.sum_mul,S.p_unit,one_mul]

theorem actual_bare_port_strictly_exceeds_dressed (S : SpectralPort ι)
    (c L d : ℝ) (hc : 0≤c) (hL : 0≤L) (hd : 0<d)
    (hg : ∀ i, d≤S.mass i^2) (hs : baseVisibleSpread S) :
    0<compressedPort S.dynamics c L ∧
      compressedPort S.dynamics c L<barePortKernel S c L ∧ barePortKernel S c L ≤ (L+d)⁻¹ := by
  obtain ⟨i,hi,j,hj,hip,hjp,hij⟩ := measuredSpread_implies_visible_levels S hs
  have e := first_order_lt_spring S.dynamics L hL i j hi hj hip hjp hij
  rw [S.dynamics_T,S.dynamics_beta] at e
  have ht : 0≤S.T L := by unfold SpectralPort.T; positivity
  have hP : 0<1+c*S.T L := by positivity
  have hdress := (compressedPort_bound S.dynamics c L d hc hL hd (S.dynamics_gap d hg)).1
  refine ⟨hdress, ?_, ?_⟩
  · unfold compressedPort barePortKernel
    rw [S.dynamics_T]
    exact div_lt_div_of_pos_right e hP
  · unfold barePortKernel
    have hβ : 0≤S.beta L := ht.trans e.le
    exact (div_le_self hβ (by linarith [mul_nonneg hc ht])).trans (reduced_beta_bound S L d hL hd hg)

private theorem bare_radial_bound_integrable (d : ℝ) (hd : 0<d) :
    IntegrableOn (fun s : ℝ => ((s+d)^2)⁻¹) (Ioi (0:ℝ)) := by
  let f := fun L : ℝ => (L^2)⁻¹
  have hm : (fun t : ℝ => t+d) '' Ioi 0 = Ioi d := by
    ext t; constructor
    · rintro ⟨x,hx,rfl⟩
      change d<x+d
      linarith [show 0<x from hx]
    · intro ht
      exact ⟨t-d,by change 0<t-d; linarith [show d<t from ht],by ring⟩
  have hF := (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hd).congr_fun
    (g:=f) (fun t ht => by
      change t ^ (-2:ℝ) = (t^2)⁻¹
      rw [Real.rpow_neg (by linarith [show d<t from ht]),Real.rpow_two])
    measurableSet_Ioi
  have hD : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt (fun t : ℝ => t+d) (1:ℝ) (Ioi 0) t :=
    fun t _ => by simpa using ((hasDerivAt_id t).add_const d).hasDerivWithinAt
  have hInj : InjOn (fun t : ℝ => t+d) (Ioi 0) := (add_left_injective d).injOn
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hD hInj f).1 (hm.symm ▸ hF)
  simpa [f] using h

theorem actual_bare_port_overspends_same_zero_momentum_budget (S : SpectralPort ι)
    (c d : ℝ) (hc : 0≤c) (hd : 0<d)
    (hg : ∀ i, d≤S.mass i^2) (hs : baseVisibleSpread S) :
    (∫ L in Ioi (0:ℝ), (compressedPort S.dynamics c L)^2) <
      ∫ L in Ioi (0:ℝ), (barePortKernel S c L)^2 := by
  let ν := volume.restrict (Ioi (0:ℝ))
  let a := fun L => (compressedPort S.dynamics c L)^2
  let b := fun L => (barePortKernel S c L)^2
  have hma : Measurable a := by
    unfold a compressedPort
    simp only [S.dynamics_T]
    unfold SpectralPort.T SpectralPort.alpha SpectralPort.beta
    fun_prop
  have hmb : Measurable b := by unfold b barePortKernel SpectralPort.T SpectralPort.alpha SpectralPort.beta; fun_prop
  have he : ∀ᵐ L ∂ν, L ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  have hbounds : ∀ᵐ L ∂ν, a L<b L ∧ b L≤((L+d)^2)⁻¹ := by
    filter_upwards [he] with L hL
    obtain ⟨h0,h1,h2⟩ := actual_bare_port_strictly_exceeds_dressed S c L d hc hL.le hd hg hs
    change (compressedPort S.dynamics c L)^2 < (barePortKernel S c L)^2 ∧
      (barePortKernel S c L)^2≤((L+d)^2)⁻¹
    exact ⟨pow_lt_pow_left₀ h1 h0.le (by decide), by rw [← inv_pow]; exact pow_le_pow_left₀ (h0.trans h1).le h2 _⟩
  have hb : Integrable b ν := by
    refine (bare_radial_bound_integrable d hd).mono' hmb.aestronglyMeasurable ?_
    filter_upwards [hbounds] with L hL
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hL.2
  have ha : Integrable a ν := by
    refine hb.mono' hma.aestronglyMeasurable ?_
    filter_upwards [hbounds] with L hL
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hL.1.le
  have hsupp : Function.support (fun L => b L-a L) =ᵐ[ν] univ :=
    hbounds.mono fun L hL => iff_true_intro (sub_pos.mpr hL.1).ne'
  have hpos : 0 < ∫ L, b L-a L ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae (hbounds.mono fun L hL => (sub_pos.mpr hL.1).le)
      (hb.sub ha),measure_congr hsupp]
    unfold ν
    rw [Measure.restrict_apply_univ,Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [integral_sub hb ha] at hpos
  exact sub_pos.mp hpos

#print axioms actual_bare_port_strictly_exceeds_dressed
#print axioms actual_bare_port_overspends_same_zero_momentum_budget
end
end SAQG.Full.Dynamics
