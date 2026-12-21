import Dynamics.MovingShearGapChart
import Release.AtomicInversion

/-! Source §31.2's original bare secular function, ordered active
gaps, and positive inverse-load pole residue. A positive common
normalization does not change any zero. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Release.MeasuredFirstBranch
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedChart SAQG.Full.Dynamics.LoadedBranches
open SAQG.Release.AtomicInversion
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
def orderedSecularAtomic {n : ℕ} (S : SpectralPort ι) (e : Fin (n+1) ≃ ι)
    (H : StrictMono (baseGap S ∘ e)) (hv : ∀ i,0<S.w i) : Atomic n := by
  let d := ∑ j : Fin (n+1),S.w (e j)/baseGap S (e j)
  have P (j : ι) : 0<baseGap S j := pow_pos (S.positive j) 2
  have D : 0<d := Finset.sum_pos (fun i _=>div_pos (hv _) (P _)) Finset.univ_nonempty
  refine {
    mass := baseGap S ∘ e
    line := fun i=>S.w (e i)/d
    reserve := 0
    ordered := H
    mass_pos := fun i=>P _
    line_pos := fun i=>div_pos (hv _) D
    reserve_nonneg := le_rfl
    norm := ?_ }
  rw [zero_add]
  calc
    (∑ j : Fin (n+1), S.w (e j)/d/baseGap S (e j)) =
        ∑ j : Fin (n+1), d⁻¹*(S.w (e j)/baseGap S (e j)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 1 := by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ D.ne'

omit [DecidableEq ι] [Nonempty ι] in
theorem original_bare_secular_interlacing {n : ℕ} (S : SpectralPort ι) (e : Fin (n+1) ≃ ι)
    (H : StrictMono (baseGap S ∘ e)) (hv : ∀ i,0<S.w i) (i : Fin n) :
    ∃! y : ℝ, y∈Ioo (baseGap S (e i.castSucc)) (baseGap S (e i.succ)) ∧ secular S y=0 := by
  let A := orderedSecularAtomic S e H hv
  let d := ∑ j : Fin (n+1),S.w (e j)/baseGap S (e j)
  have D : 0<d :=
    Finset.sum_pos (fun i _=>div_pos (hv _) (pow_pos (S.positive (e i)) 2)) Finset.univ_nonempty
  have Eq (y : ℝ) : clamped A y=d⁻¹*secular S y := by
    change 0+(∑ j : Fin (n+1),S.w (e j)/d/(baseGap S (e j)-y))=_
    rw [zero_add,secular,Finset.mul_sum]
    calc
      _ = ∑ j : Fin (n+1), d⁻¹*(S.w (e j)/(baseGap S (e j)-y)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := Fintype.sum_equiv e _ _ (fun _=>rfl)
  have E := gap_unique_zero A i
  change ∃! y : ℝ, y∈Ioo (baseGap S (e i.castSucc)) (baseGap S (e i.succ)) ∧ clamped A y=0 at E
  simpa only [Eq, mul_eq_zero, inv_ne_zero D.ne', false_or] using E

omit [DecidableEq ι] in
/-- At a true simple secular zero the source coefficient of
1/(t-y) is strictly positive, with the exact derivative normalization. -/
theorem original_inverse_load_positive_residue (S : SpectralPort ι)
    (t : ℝ) (H : secular S t=0) (N : ∀ i,t≠baseGap S i) (hv : ∀ i,0<S.w i) :
    0<(secularSlope S t)⁻¹ ∧
    Tendsto (fun y : ℝ=>(t-y)*(-(secular S y)⁻¹)) (𝓝[≠] t) (𝓝 (secularSlope S t)⁻¹) := by
  have D : 0<secularSlope S t :=
    Finset.sum_pos (fun i _=>div_pos (hv i) (sq_pos_of_ne_zero (sub_ne_zero.2 (N i).symm)))
      Finset.univ_nonempty
  refine ⟨inv_pos.2 D,?_⟩
  have T := (secular_hasDerivAt S t N).tendsto_slope
  have T' := T.inv₀ D.ne'
  apply T'.congr'
  filter_upwards with y
  unfold _root_.slope
  rw [H]
  simp only [vsub_eq_sub,sub_zero,smul_eq_mul,mul_inv_rev,inv_inv]
  ring

theorem entire_actual_lowest_below_first_secular_zero (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x t : ℝ) (X : 0≤x) (T : t∈BareSector S B.first) (Z : secular S t=0)
    (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) : lowest S x<t := by
  rcases X.eq_or_lt with X₀|X₀
  · rw [←X₀,zero_load_first S B]
    exact T.1
  · obtain ⟨L,U⟩ := lowest_in_first_gap S B x X₀ hv hd
    have S₀ : lowest S x ∈ BareSector S B.first := by
      refine ⟨L,fun i Hi=>U.trans_le (B.second_le i ?_)⟩
      intro E
      rw [E] at Hi
      exact (lt_irrefl _ Hi)
    have E : secular S (lowest S x) = -x⁻¹ := by
      rw [lowest_eq S x X]
      exact loaded_secular_equation S x X₀ hv hd _
    apply (secular_strictMono_sector S hv B.first).lt_iff_lt S₀ T |>.1
    rw [E,Z]
    exact neg_lt_zero.2 (inv_pos.2 X₀)

#print axioms original_bare_secular_interlacing
#print axioms original_inverse_load_positive_residue
#print axioms entire_actual_lowest_below_first_secular_zero
end
end SAQG.Full.Dynamics.Section31
