import Dynamics.DoubleArmQuadraticCore
import Dynamics.DoubleArmLowQuarticControl
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Order.Chebyshev

/-! Strong convergence on every fixed finite number-coordinate core
of the original same-guide Hamiltonian (not just its quadratic fit).
The min–max and domain passages are deliberately separate. -/
noncomputable section
open Matrix Filter Topology
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1800000

private theorem original_normSq_add (u v : State N) :
    normSq (u+v) ≤ 2*(normSq u+normSq v) := by
  unfold normSq dotProduct
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change (u i+v i)*(u i+v i) ≤ 2*(u i*u i+v i*v i)
  nlinarith only [sq_nonneg (u i-v i)]

private theorem original_normSq_three (u v w : State N) :
    normSq (u+v+w) ≤ 4*(normSq u+normSq v+normSq w) := by
  have H := original_normSq_add (u+v) w
  have H' := original_normSq_add u v
  linarith only [H,H',normSq_nonneg w]

private theorem original_normSq_sum_le {α : Type*} (s : Finset α) (u : α→State N) :
    normSq (∑ k ∈ s,u k) ≤ (s.card:ℝ)*(∑ k ∈ s,normSq (u k)) := by
  unfold normSq dotProduct
  simp only [Finset.sum_apply,← pow_two]
  calc
    _ ≤ ∑ i : Fin (N+1), (s.card:ℝ)*(∑ k ∈ s,(u k i)^2) :=
      Finset.sum_le_sum fun i _=>sq_sum_le_card_mul_sum_sq (s:=s) (f:=fun k=>u k i)
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_comm]

def limitingQuietOscillatorImage (N k : ℕ) (B τ : ℝ) : State N :=
  (B*(limitingLeftHopping k*limitingLeftHopping (k-1))) • rotatedNaturalState N (k-2) +
  (B*((limitingLeftHopping k)^2+(limitingPositionHopping k)^2)+τ*(k:ℝ)) • rotatedNaturalState N k +
  (B*(limitingPositionHopping k*limitingPositionHopping (k+1))) • rotatedNaturalState N (k+2)

theorem actual_guide_hamiltonian_core_basis_limit
    (P : GuideSupport) (ν L X a b d ħ Ω : ℝ) (k : ℕ)
    (hν : 0 ≤ ν) (hL : 0 ≤ L) (hX : 0 < X) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hg : ∀ i ∈ P.levels,d ≤ i.mass^2) :
    let B := ν*L*quietQuadratic P X a b d hd hg
    Tendsto (fun N : ℕ=>normSq ((loadHamiltonian P N ν L X a b ħ Ω *ᵥ rotatedNaturalState N k) -
      limitingQuietOscillatorImage N k B (ħ*Ω))) atTop (𝓝 0) := by
  intro B
  let τ := ħ*Ω
  let j : ℕ→ℝ := spinJ
  let C := ν*L*(guideWorkJ P X a b*quietFourthEnvelope X d)
  let Q := 2*((k+4:ℕ):ℝ)+2
  let Lf := fun N=>B*(j N/(j N+1))*(finiteLeftHopping N k*finiteLeftHopping N (k-1))
  let Mf := fun N=>B*(j N/(j N+1))*((finiteLeftHopping N k)^2+(rescaledSchwingerHopping N k)^2)+τ*(k:ℝ)
  let Rf := fun N=>B*(j N/(j N+1))*(rescaledSchwingerHopping N k*rescaledSchwingerHopping N (k+1))
  let Ll := B*(limitingLeftHopping k*limitingLeftHopping (k-1))
  let Ml := B*((limitingLeftHopping k)^2+(limitingPositionHopping k)^2)+τ*(k:ℝ)
  let Rl := B*(limitingPositionHopping k*limitingPositionHopping (k+1))
  let e := fun N=>(Lf N-Ll)^2+(Mf N-Ml)^2+(Rf N-Rl)^2
  have ⟨hCL, hCM, hCR⟩ := actual_quiet_quadratic_band_coefficients_atTop k B τ
  have ht : Tendsto e atTop (𝓝 0) := by
    change Tendsto Lf atTop (𝓝 Ll) at hCL
    change Tendsto Mf atTop (𝓝 Ml) at hCM
    change Tendsto Rf atTop (𝓝 Rl) at hCR
    simpa [e] using (((hCL.sub_const Ll).pow 2).add ((hCM.sub_const Ml).pow 2)).add ((hCR.sub_const Rl).pow 2)
  have hRadius : Tendsto (fun N : ℕ => (j N+1)⁻¹) atTop (𝓝 0) := by
    have H : Tendsto (fun N : ℕ => ((N+2:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    convert H.const_mul (2:ℝ) using 1
    · funext n
      have hp : 0 < (n:ℝ)+2 := by positivity
      have hq : 0 < (n:ℝ)/2+1 := by positivity
      change ((n:ℝ)/2+1)⁻¹=2*((n+2:ℕ):ℝ)⁻¹
      push_cast
      field_simp [hp.ne',hq.ne']
      <;> ring
    · norm_num
  have hFour : Tendsto (fun N : ℕ => (C/(j N+1))^2*Q^4) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((hRadius.const_mul C).pow 2).mul_const (Q^4)
  have hDom : Tendsto (fun N : ℕ => 2*((C/(j N+1))^2*Q^4+4*e N)) atTop (𝓝 0) := by
    simpa using (hFour.add (ht.const_mul (4:ℝ))).const_mul (2:ℝ)
  refine squeeze_zero' (Filter.Eventually.of_forall fun N=>normSq_nonneg _) ?_ hDom
  filter_upwards [eventually_ge_atTop (k+5)] with N hN
  let U := fun r=>rotatedNaturalState N r
  let H := loadHamiltonian P N ν L X a b ħ Ω
  let HQ := quadraticQuietSpinHamiltonian P N ν L X a b d ħ Ω hd hg
  let T := limitingQuietOscillatorImage N k B τ
  have hu (r : ℕ) (hr : r < N) : normSq (U r)=1 := by
    unfold U rotatedNaturalState
    rw [dif_pos (by omega : r < N+1)]
    exact rotatedUnitState_unit_low N ⟨r,by omega⟩ hr
  have hQ₀ := actual_quiet_quadratic_core_matrix P N k ν L X a b d ħ Ω hd hg (by omega)
  have hQ : HQ *ᵥ U k = Lf N • U (k-2)+Mf N • U k+Rf N • U (k+2) := by
    rw [hQ₀]
    unfold finitePositionSquareOn Lf Mf Rf τ j
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change (B*(spinJ N/(spinJ N+1)))*_+(ħ*Ω*(k:ℝ))*_ = _
    ring
  have hDiff : HQ *ᵥ U k-T =
      (Lf N-Ll) • U (k-2)+(Mf N-Ml) • U k+(Rf N-Rl) • U (k+2) := by
    rw [hQ]
    unfold T limitingQuietOscillatorImage
    change _ - (Ll • U (k-2)+Ml • U k+Rl • U (k+2))=_
    funext i
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hLimitBand : normSq (HQ *ᵥ U k-T) ≤ 4*e N := by
    rw [hDiff]
    have H' := original_normSq_three ((Lf N-Ll) • U (k-2)) ((Mf N-Ml) • U k) ((Rf N-Rl) • U (k+2))
    rw [normSq_scale,normSq_scale,normSq_scale,hu (k-2) (by omega),hu k (by omega),hu (k+2) (by omega)] at H'
    simpa [e] using H'
  let i : Fin (N+1) := ⟨k,by omega⟩
  have hU : U k=rotatedUnitState N i := by
    unfold U rotatedNaturalState i
    rw [dite_eq_left (show k < N+1 by omega)]
  have hRemainder : normSq ((H-HQ) *ᵥ U k) ≤ (C/(j N+1))^2*Q^4 := by
    rw [hU]
    have H' := actual_low_number_quartic_norm_bound P N (k+4) ν L X a b d ħ Ω
      hν hL hX ha hb hd hg i (by omega) (by change k+4 ≤ k+4; exact le_rfl)
    convert H' using 2 <;> unfold Q <;> ring
  have hSplit : H *ᵥ U k-T = (H-HQ) *ᵥ U k+(HQ *ᵥ U k-T) := by
    rw [Matrix.sub_mulVec]
    abel
  change normSq (H *ᵥ U k-T) ≤ _
  rw [hSplit]
  exact (original_normSq_add _ _).trans (by linarith only [hLimitBand,hRemainder])

theorem actual_guide_hamiltonian_arbitrary_finite_core_limit
    (P : GuideSupport) (ν L X a b d ħ Ω : ℝ) (s : Finset ℕ) (c : ℕ→ℝ)
    (hν : 0 ≤ ν) (hL : 0 ≤ L) (hX : 0 < X) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hg : ∀ i ∈ P.levels,d ≤ i.mass^2) :
    let B := ν*L*quietQuadratic P X a b d hd hg
    Tendsto (fun N : ℕ=>normSq (
      (loadHamiltonian P N ν L X a b ħ Ω *ᵥ (∑ k ∈ s,(c k) • rotatedNaturalState N k)) -
      (∑ k ∈ s,(c k) • limitingQuietOscillatorImage N k B (ħ*Ω)))) atTop (𝓝 0) := by
  intro B
  let Hv := fun (N k : ℕ) => (loadHamiltonian P N ν L X a b ħ Ω *ᵥ rotatedNaturalState N k) -
    limitingQuietOscillatorImage N k B (ħ*Ω)
  have h (k : ℕ) : Tendsto (fun N : ℕ=>normSq ((c k) • Hv N k)) atTop (𝓝 0) := by
    simp_rw [normSq_scale]
    simpa using (actual_guide_hamiltonian_core_basis_limit P ν L X a b d ħ Ω k hν hL hX ha hb hd hg).const_mul ((c k)^2)
  have ht : Tendsto (fun N : ℕ=> (s.card:ℝ)*(∑ k ∈ s,normSq ((c k) • Hv N k))) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum s (fun k _=>h k)).const_mul (s.card:ℝ)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _=>normSq_nonneg _) (Filter.Eventually.of_forall fun N=>?_) ht
  have hSplit :
      (loadHamiltonian P N ν L X a b ħ Ω *ᵥ (∑ k ∈ s,(c k) • rotatedNaturalState N k)) -
      (∑ k ∈ s,(c k) • limitingQuietOscillatorImage N k B (ħ*Ω)) =
        ∑ k ∈ s,(c k) • Hv N k := by
    let H := loadHamiltonian P N ν L X a b ħ Ω
    have hh (s' : Finset ℕ) : H *ᵥ (∑ k ∈ s',(c k) • rotatedNaturalState N k) =
        ∑ k ∈ s',(c k) • (H *ᵥ rotatedNaturalState N k) := by
      classical
      induction s' using Finset.induction_on with
      | empty => simp
      | insert a s hs IH =>
          rw [Finset.sum_insert hs,Finset.sum_insert hs,Matrix.mulVec_add,IH,Matrix.mulVec_smul]
    change H *ᵥ (∑ k ∈ s,(c k) • rotatedNaturalState N k)-_ = _
    rw [hh s,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp [Hv,H,smul_sub]
  rw [hSplit]
  exact original_normSq_sum_le s (fun k=>(c k) • Hv N k)

#print axioms actual_guide_hamiltonian_core_basis_limit
#print axioms actual_guide_hamiltonian_arbitrary_finite_core_limit
end SAQG.Full.Dynamics.DoubleArm
