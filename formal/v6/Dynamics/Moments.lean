import Dynamics.Shear

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SAQG.Full.Dynamics

/-! §15 dsp:moments, dsp:bounds. Continuum moment and remainder estimates
for precisely the physical shear measure of Dynamics.Shear. -/

def PositiveShearMeasure.mass (P : PositiveShearMeasure) : ℝ := P.mu.real Set.univ
def PositiveShearMeasure.inverseMoment (P : PositiveShearMeasure) (n : ℕ) : ℝ :=
  ∫ s, (s⁻¹)^n ∂P.mu

private theorem inverseMoment_integrable (P : PositiveShearMeasure) (n : ℕ) :
    Integrable (fun s => (s⁻¹)^n) P.mu := by
  let _ := P.finite
  have hm : Measurable (fun (s:ℝ) => (s⁻¹)^n) := by fun_prop
  refine (integrable_const (P.minGap⁻¹^n)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [P.gap] with s hs
  have hp := P.gap_pos.trans_le hs
  have H := inv_anti₀ P.gap_pos hs
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (inv_nonneg.mpr hp.le) H n

private theorem moment_nonneg (P : PositiveShearMeasure) (n : ℕ) :
    0 ≤ P.inverseMoment n := by
  unfold PositiveShearMeasure.inverseMoment
  apply integral_nonneg_of_ae
  filter_upwards [P.gap] with s hs
  have hp := P.gap_pos.trans_le hs
  positivity

theorem shear_moments_bound (P : PositiveShearMeasure) (completion : ℝ)
    (hc : 0 ≤ completion) :
    let F := completion+P.mass
    let m1 := P.inverseMoment 1
    let m2 := P.inverseMoment 2
    0 ≤ m1 ∧ m1 ≤ F/P.minGap ∧ m1^2 ≤ F*m2 := by
  let _ := P.finite
  let F := completion+P.mass
  let m1 := P.inverseMoment 1
  let m2 := P.inverseMoment 2
  change 0 ≤ m1 ∧ m1 ≤ F/P.minGap ∧ m1^2 ≤ F*m2
  have hm1 : 0 ≤ m1 := moment_nonneg P 1
  have hm2 : 0 ≤ m2 := moment_nonneg P 2
  have hm : 0 ≤ P.mass := by unfold PositiveShearMeasure.mass Measure.real; positivity
  have hF : P.mass ≤ F := by unfold F; linarith
  have Fc : 0 ≤ F := hm.trans hF
  have h1 : m1 ≤ P.mass/P.minGap := by
    unfold m1 PositiveShearMeasure.inverseMoment PositiveShearMeasure.mass
    rw [div_eq_mul_inv,← smul_eq_mul, ← integral_const]
    apply integral_mono_ae (inverseMoment_integrable P 1) (integrable_const _)
    filter_upwards [P.gap] with s hs
    simpa only [pow_one] using inv_anti₀ P.gap_pos hs
  refine ⟨hm1, h1.trans (div_le_div_of_nonneg_right hF P.gap_pos.le), ?_⟩
  by_cases hf : F = 0
  · have : m1 = 0 := by
      rw [hf] at hF
      have H : P.mass = 0 := le_antisymm hF hm
      rw [H,zero_div] at h1
      exact le_antisymm h1 hm1
    rw [hf,this]
    norm_num
  · let d := m1/F
    have hp : 0 ≤ ∫ s, (s⁻¹-d)^2 ∂P.mu := integral_nonneg fun _ => sq_nonneg _
    have hB : Integrable (fun s => 2*d*(s⁻¹)^1) P.mu :=
      (inverseMoment_integrable P 1).const_mul _
    have hC : Integrable (fun _ : ℝ => d^2) P.mu := integrable_const _
    have hA := inverseMoment_integrable P 2
    have hId :
      (∫ s, (s⁻¹-d)^2 ∂P.mu) = m2-2*d*m1+d^2*P.mass := by
      calc
        _ = ∫ s, (s⁻¹)^2-2*d*(s⁻¹)^1+d^2 ∂P.mu := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun s => by ring)
        _ = _ := by
          have hs := integral_add (hA.sub hB) hC
          have hd2 := integral_sub hA hB
          simp only [Pi.sub_apply] at hs hd2
          rw [hs, hd2,integral_const_mul,integral_const]
          change m2-2*d*m1+P.mass*d^2 = _
          ring
    rw [hId] at hp
    have hdpos : 0 ≤ d^2 := sq_nonneg d
    have happ := mul_le_mul_of_nonneg_left hF hdpos
    have hsum : 0 ≤ m2-2*d*m1+d^2*F := by linarith
    have hFpos : 0 < F := lt_of_le_of_ne Fc (Ne.symm hf)
    have hnext := mul_nonneg hsum hFpos.le
    have he : (m2-2*d*m1+d^2*F)*F = F*m2-m1^2 := by
      unfold d
      field_simp
      ring
    rw [he] at hnext
    linarith

theorem shear_response_remainder (P : PositiveShearMeasure) (z : ℝ) (hz : 0 ≤ z) :
    let R := z^3*(∫ s, ((s^2)*(s+z))⁻¹ ∂P.mu)
    P.response z = P.mass-z*P.inverseMoment 1+z^2*P.inverseMoment 2-R ∧
      0 ≤ R ∧ R ≤ z^3*P.inverseMoment 3 := by
  let r := fun s : ℝ => ((s^2)*(s+z))⁻¹
  have hB : ∀ᵐ s ∂P.mu, 0 ≤ r s ∧ r s ≤ (s⁻¹)^3 := by
    filter_upwards [P.gap] with s hs
    have sp := P.gap_pos.trans_le hs
    unfold r
    constructor
    · positivity
    · rw [inv_pow]
      apply inv_anti₀ (by positivity)
      calc
        s^3 = s^2*s := by ring
        _ ≤ s^2*(s+z) := by gcongr; linarith
  have hm : Measurable r := by unfold r; fun_prop
  have hi : Integrable r P.mu := (inverseMoment_integrable P 3).mono' hm.aestronglyMeasurable
    (hB.mono fun s hs => by simpa [Real.norm_eq_abs,abs_of_nonneg hs.1] using hs.2)
  have h0 := integral_nonneg_of_ae (hB.mono fun _ hs => hs.1)
  have h3 := integral_mono_ae hi (inverseMoment_integrable P 3) (hB.mono fun _ hs => hs.2)
  let _ := P.finite
  have hM : Integrable (fun _ : ℝ => (1:ℝ)) P.mu := integrable_const _
  have h1 : Integrable (fun s => z*(s⁻¹)^1) P.mu := (inverseMoment_integrable P 1).const_mul _
  have h2 : Integrable (fun s => z^2*(s⁻¹)^2) P.mu := (inverseMoment_integrable P 2).const_mul _
  have hR : Integrable (fun s => z^3*r s) P.mu := hi.const_mul _
  change _ = _ - z^3*(∫ s,r s ∂P.mu) ∧ _
  refine ⟨?_, mul_nonneg (by positivity) h0, mul_le_mul_of_nonneg_left h3 (by positivity)⟩
  unfold PositiveShearMeasure.response PositiveShearMeasure.inverseMoment PositiveShearMeasure.mass
  calc
    _ = ∫ s, 1-z*(s⁻¹)^1+z^2*(s⁻¹)^2-z^3*r s ∂P.mu := by
      apply integral_congr_ae
      filter_upwards [P.gap] with s hs
      have sp := P.gap_pos.trans_le hs
      unfold r
      have den : s+z ≠ 0 := (by positivity : 0 < s+z).ne'
      field_simp [sp.ne',den]
      ring
    _ = _ := by
      have Hsub := integral_sub ((hM.sub h1).add h2) hR
      have Hadd := integral_add (hM.sub h1) h2
      have Hsub1 := integral_sub hM h1
      simp only [Pi.sub_apply,Pi.add_apply] at Hsub Hadd Hsub1
      rw [Hsub,Hadd,Hsub1]
      simp [integral_const_mul,integral_const,smul_eq_mul]

#print axioms shear_moments_bound
#print axioms shear_response_remainder

end SAQG.Full.Dynamics
