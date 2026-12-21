import Dynamics.MovingShearComplianceTail
import Dynamics.MovingShearNuBase

/-! Original source tail law for the exact compliance Stieltjes ν. -/
namespace SAQG.Full.Dynamics.MovingShearActualNuTail
open SAQG.Quantum MeasureTheory Filter Set
open MovingShearComplianceTail MovingShearNuBase
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 510000

variable {ι : Type*} [Fintype ι]

private def inverseGuide (P : Support ℝ) (δ : ℝ) (hd : 0<δ)
    (hg : ∀ j∈P.levels, δ≤j.mass^2) (y : ℝ) : Ici (0:ℝ) :=
  (GuideOrderIso P δ hd hg).symm ⟨max y (guideF P 0),mem_Ici.mpr (le_max_right _ _)⟩

private theorem inverse_atTop (P : Support ℝ) (δ : ℝ) (hd : 0<δ)
    (hg : ∀ j∈P.levels, δ≤j.mass^2) :
    Tendsto (fun y => (inverseGuide P δ hd hg y).val) atTop atTop := by
  let E := GuideOrderIso P δ hd hg
  refine tendsto_atTop.2 (fun r => ?_)
  let x : Ici (0:ℝ) := ⟨max 0 r,mem_Ici.mpr (le_max_left _ _)⟩
  filter_upwards [eventually_ge_atTop (E x).val] with y hy
  have H : E x ≤ (⟨max y (guideF P 0),mem_Ici.mpr (le_max_right _ _)⟩ : Ici (guideF P 0)) :=
    hy.trans (le_max_left _ _)
  have H' := E.symm.monotone H
  rw [E.symm_apply_apply] at H'
  exact (le_max_right 0 r).trans (show x.val ≤ (inverseGuide P δ hd hg y).val from H')

private theorem inverse_matches (P : Support ℝ) (δ : ℝ) (hd : 0<δ)
    (hg : ∀ j∈P.levels, δ≤j.mass^2) (y : ℝ) (hy : guideF P 0≤y) :
    guideF P (inverseGuide P δ hd hg y).val=y := by
  let E := GuideOrderIso P δ hd hg
  have H := congrArg Subtype.val (E.apply_symm_apply
      (⟨max y (guideF P 0),mem_Ici.mpr (le_max_right _ _)⟩ : Ici (guideF P 0)))
  exact H.trans (max_eq_left hy)

theorem original_compliance_cdf_mass_limit (S : SpectralPort ι) (δ : ℝ) (hd : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) :
    Tendsto (fun y : ℝ => y^2 * (1-guideCDF S.dynamics δ hd (S.dynamics_gap δ hg) y))
      atTop (𝓝 (variance S)) := by
  let h := S.dynamics_gap δ hg
  have L := (original_compliance_missing_mass_inverse_square S δ hd hg).comp
    (inverse_atTop S.dynamics δ hd h)
  apply L.congr'
  filter_upwards [eventually_ge_atTop (guideF S.dynamics 0)] with y hy
  change (guideF S.dynamics (inverseGuide S.dynamics δ hd h y).val)^2 *
      (1-guideCDF S.dynamics δ hd h (guideF S.dynamics (inverseGuide S.dynamics δ hd h y).val))
      =y^2*(1-guideCDF S.dynamics δ hd h y)
  rw [inverse_matches S.dynamics δ hd h y hy]

theorem original_compliance_true_nu_inverse_square_tail (S : SpectralPort ι)
    (δ : ℝ) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    Tendsto (fun y : ℝ => y^2*(actualNu S δ hd hg).real (Ioi y))
      atTop (𝓝 (variance S)) := by
  simp_rw [original_compliance_real_tail_eq S δ hd hg]
  exact original_compliance_cdf_mass_limit S δ hd hg

theorem original_compliance_true_nu_tail_envelope (S : SpectralPort ι)
    (δ : ℝ) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2)
    (vis : ∃ i j, 0<S.w i ∧ 0<S.w j ∧ S.mass i^2≠S.mass j^2) :
    ∃ R : ℝ, 1<R ∧ ∀ y≥R,
      variance S/(2*y^2) ≤ (actualNu S δ hd hg).real (Ioi y) ∧
      (actualNu S δ hd hg).real (Ioi y) ≤ 2*variance S/y^2 := by
  have V := actual_visible_squared_mass_variance_pos S vis
  have H := (original_compliance_true_nu_inverse_square_tail S δ hd hg).eventually
    (Ioo_mem_nhds (show variance S/2<variance S by linarith)
      (show variance S<2*variance S by linarith))
  obtain ⟨r,hr⟩ := eventually_atTop.1 H
  refine ⟨max 2 r, (by linarith [le_max_left (2:ℝ) r]), ?_⟩
  intro y hy
  have Y : 0<y := by linarith [le_max_left (2:ℝ) r]
  have Q : 0<y^2 := sq_pos_of_pos Y
  have B := hr y ((le_max_right (2:ℝ) r).trans hy)
  refine ⟨(div_le_iff₀ (mul_pos (by norm_num) Q)).2 ?_,(le_div_iff₀ Q).2 ?_⟩
  · nlinarith only [B.1]
  · simpa only [mul_comm] using B.2.le

#print axioms original_compliance_cdf_mass_limit
#print axioms original_compliance_true_nu_inverse_square_tail
#print axioms original_compliance_true_nu_tail_envelope
end
end SAQG.Full.Dynamics.MovingShearActualNuTail
