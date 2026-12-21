import Dynamics.MovingShearGapChart
import Mathlib.Analysis.Asymptotics.Lemmas

/-! §30.2: exact finite harmonic-gap inference from the first physical
optical coefficient, not an arithmetic mean or an unresolved second
edge. -/
namespace SAQG.Full.Dynamics.MovingShearHarmonic
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.MovingShearCentred SAQG.Full.Dynamics.MovingShearGapChart
open SAQG.Release.MeasuredFirstBranch Filter Set Asymptotics
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def edgeDeficitSlope (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0≤x) : ℝ :=
  higherReturn S x hx 0/(5*chartWeight S B x)

theorem actual_edge_difference_slope_from_bigO (R : ℝ → ℝ) (b : ℝ)
    (h : (fun d : ℝ => R d-(1-b*d)) =O[𝓝[>] (0:ℝ)] (fun d => d^2)) :
    Tendsto (fun d : ℝ => (1-R d)/d) (𝓝[>] (0:ℝ)) (𝓝 b) := by
  obtain ⟨C,hB⟩ := isBigO_iff.mp h
  have ho : (fun d : ℝ => (R d-(1-b*d))/d) =O[𝓝[>] (0:ℝ)] fun d => d := by
    refine isBigO_iff.mpr ⟨C,?_⟩
    filter_upwards [hB,self_mem_nhdsWithin] with d he hd
    change 0<d at hd
    change ‖(R d-(1-b*d))/d‖≤C*‖d‖
    rw [norm_div,Real.norm_of_nonneg hd.le]
    apply (div_le_iff₀ hd).2
    rw [Real.norm_of_nonneg (sq_nonneg _)] at he
    simpa only [pow_two,mul_assoc] using he
  have hz := ho.trans_tendsto (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  have H := (tendsto_const_nhds (x:=b)).sub hz
  simp only [sub_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with d hd
  change b-(R d-(1-b*d))/d = (1-R d)/d
  field_simp [ne_of_gt (show 0<d from hd)]
  ring

/-- Weighted harmonic mean of squared separations, and equality for a
single higher occupied separation (e.g. two visible levels total). -/
theorem original_inferred_harmonic_gap (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x : ℝ) (hx : 0≤x) (hw : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S)) :
    let q := chartWeight S B x
    let b := edgeDeficitSlope S B x hx
    let g := gapAt S B x hx
    0<b ∧ (1-q)/(5*q*b)=(1-q)/higherReturn S x hx 0 ∧
      g≤(1-q)/(5*q*b) ∧
    ((∀ i≠firstIndex S x hx, (loadedPort S x hx).mass i-lowest S x=g) →
      (1-q)/(5*q*b)=g) := by
  intro q b g
  let D := Finset.univ.erase (firstIndex S x hx)
  let p := (loadedPort S x hx).p
  let H := higherReturn S x hx 0
  have hq : 0<q := actual_first_projector_pos S B x hx hw hd
  have hg : 0<g := actual_gapAt_pos S B x hx hw hd
  have hH : 0<H := (original_return_positive S B x hx hw hd hg).1
  have hK : 5*q*b=H := by
    change 5*q*(H/(5*q))=H
    field_simp [hq.ne']
  have hp : ∑ i ∈ D, p i=1-q := by
    have he := Finset.sum_erase_add _ p (Finset.mem_univ (firstIndex S x hx))
    have hq' : p (firstIndex S x hx) = q := (chartWeight_eq S B x hx hw hd).symm
    rw [(loadedPort S x hx).p_unit,hq'] at he
    exact (eq_sub_iff_add_eq).2 he
  have hB : H ≤ (1-q)/g := by
    rw [← hp,Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    have h₁ := (secondIndex_spec S B x hx).2 i (Finset.mem_erase.mp hi).1
    have h₂ : g≤(loadedPort S x hx).mass i-lowest S x := by unfold g gapAt; linarith
    change p i/((loadedPort S x hx).mass i-lowest S x-0)≤p i/g
    rw [sub_zero]
    exact div_le_div_of_nonneg_left ((loadedPort S x hx).p_nonneg i) hg h₂
  refine ⟨div_pos hH (by positivity),by rw [hK],?_,?_⟩
  · rw [hK]
    exact (le_div_iff₀ hH).2 (by linarith [(le_div_iff₀ hg).1 hB])
  · intro he
    have hE : H=(1-q)/g := by
      rw [← hp,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      change p i/((loadedPort S x hx).mass i-lowest S x-0)=p i/g
      rw [sub_zero,he i (Finset.mem_erase.mp hi).1]
    rw [hK]
    apply (div_eq_iff hH.ne').2
    rw [hE,mul_div_cancel₀ _ hg.ne']

#print axioms actual_edge_difference_slope_from_bigO
#print axioms original_inferred_harmonic_gap
end
end SAQG.Full.Dynamics.MovingShearHarmonic
