import Dynamics.Section16Reciprocal
import Dynamics.MovingShearVariance

/-! Actual same-body compliance CDF has a positive inverse-square
missing mass whenever two different squared gaps are visible. -/
namespace SAQG.Full.Dynamics.MovingShearComplianceTail
open SAQG.Quantum Filter Set
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 450000

variable {ι : Type*} [Fintype ι]

private theorem scaled_inverse_limit (a : ℝ) :
    Tendsto (fun L : ℝ => L*(L+a)⁻¹) atTop (𝓝 1) := by
  have H : Tendsto (fun L : ℝ=>1+a/L) atTop (𝓝 1) := by
    simpa only [add_zero,id_eq] using ((tendsto_const_nhds (x:=a)).div_atTop tendsto_id).const_add (1:ℝ)
  have H' := H.inv₀ one_ne_zero
  rw [inv_one] at H'
  apply H'.congr'
  filter_upwards [eventually_gt_atTop (1+|a|)] with L hL
  have hpos : 0<L := by linarith [abs_nonneg a]
  change (1+a/L)⁻¹=L*(L+a)⁻¹
  rw [show 1+a/L=(L+a)/L by field_simp [hpos.ne'],inv_div,div_eq_mul_inv]

theorem original_compliance_missing_mass_inverse_square (S : SpectralPort ι)
    (δ : ℝ) (hδ : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    Tendsto (fun L : ℝ => (guideF S.dynamics L)^2 *
      (1-guideCDF S.dynamics δ hδ (S.dynamics_gap δ hg) (guideF S.dynamics L)))
      atTop (𝓝 (variance S)) := by
  let g := fun i : ι => S.mass i^2
  let r := fun L i => (L+g i)⁻¹
  let Q := fun L => ∑ i, S.w i*(r L i)^2
  let B := fun L => ∑ i, S.w i*r L i
  let k := fun L i => g i*(L*r L i)
  let V := fun L => weightedVariance S (k L)
  have Hk (i : ι) : Tendsto (fun L => k L i) atTop (𝓝 (g i)) := by
    simpa only [k,r,mul_one] using (scaled_inverse_limit (g i)).const_mul (g i)
  have HV1 : Tendsto (fun L => ∑ i, S.w i*k L i) atTop (𝓝 (∑ i,S.w i*g i)) :=
    tendsto_finsetSum Finset.univ (fun i _ => (Hk i).const_mul (S.w i))
  have HV2 : Tendsto (fun L => ∑ i, S.w i*(k L i)^2) atTop (𝓝 (∑ i,S.w i*(g i)^2)) :=
    tendsto_finsetSum Finset.univ (fun i _ => ((Hk i).pow 2).const_mul (S.w i))
  have hV : Tendsto V atTop (𝓝 (variance S)) := by
    simpa only [V,variance,weightedVariance,weightedMean_apply,g] using HV2.sub (HV1.pow 2)
  have h1 (L : ℝ) : guideMom S.dynamics L 1=B L := by
    simp [SpectralPort.dynamics_moment,SpectralPort.moment,B,r,g]
  have h2 (L : ℝ) : guideMom S.dynamics L 2=Q L := by
    simp [SpectralPort.dynamics_moment,SpectralPort.moment,Q,r,g]
  have hB : Tendsto (fun L => L*B L) atTop (𝓝 1) := by
    simpa only [h1,pow_one] using scaled_moment_limit S.dynamics 1
  have hQ : Tendsto (fun L => L^2*Q L) atTop (𝓝 1) := by
    simpa only [h2] using scaled_moment_limit S.dynamics 2
  have hDen := ((hB.pow 2).mul hQ)
  have hLim := hV.div hDen (by norm_num : (1:ℝ)^2*1≠0)
  simp only [one_pow,one_mul,div_one] at hLim
  apply hLim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  have hL' (i : ι) : 0<L+g i := by unfold g; positivity
  have hw : ∃ i, 0<S.w i := by
    by_contra! H
    have he (i : ι) : S.w i=0 := le_antisymm (H i) (S.w_nonneg i)
    have W := S.w_unit
    simp only [he,Finset.sum_const_zero] at W
    exact zero_ne_one W
  obtain ⟨i,hi⟩ := hw
  have hB₀ : 0<B L := by
    unfold B
    exact Finset.sum_pos' (fun j _ => mul_nonneg (S.w_nonneg j) (inv_nonneg.mpr (hL' j).le))
      ⟨i,Finset.mem_univ _,mul_pos hi (inv_pos.mpr (hL' i))⟩
  have hQ₀ : 0<Q L := by
    unfold Q
    exact Finset.sum_pos' (fun j _ => mul_nonneg (S.w_nonneg j) (sq_nonneg _))
      ⟨i,Finset.mem_univ _,mul_pos hi (sq_pos_of_pos (inv_pos.mpr (hL' i)))⟩
  have hD : V L=L^4*(Q L-(B L)^2) := by
    have HK : k L=(fun j => L+(-(L^2))*r L j) := by
      funext j
      unfold k r
      field_simp [(hL' j).ne']
      ring
    rw [show V L=weightedVariance S (k L) from rfl,HK,weightedVariance_affine]
    change (-(L^2))^2 * (Q L-(B L)^2) = _
    ring
  change V L/((L*B L)^2*(L^2*Q L)) = (guideF S.dynamics L)^2 *
    (1-guideCDF S.dynamics δ hδ (S.dynamics_gap δ hg) (guideF S.dynamics L))
  rw [guideCDF_eval _ δ L hδ (S.dynamics_gap δ hg) hL.le]
  change V L/((L*B L)^2*(L^2*Q L)) =
    (guideMom S.dynamics L 1)⁻¹^2*(1-(guideMom S.dynamics L 2/(guideMom S.dynamics L 1)^2)⁻¹)
  rw [h1,h2,hD]
  field_simp [hL.ne',hB₀.ne',hQ₀.ne']

#print axioms original_compliance_missing_mass_inverse_square
end
end SAQG.Full.Dynamics.MovingShearComplianceTail
