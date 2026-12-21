import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field

/-! Number-coordinate mass cannot escape to infinity under the
explicit 1/k tail estimate. This is the compactness rail for the
actual finite-spin number coefficients once their tail is supplied. -/
noncomputable section
open Filter Topology Set
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 900000

theorem number_prefix_normalized_compactness (w : ℕ→ℕ→ℝ) (C : ℝ)
    (hUpper : ∀ n k, (∑ l ∈ Finset.range k, (w n l)^2) ≤ 1)
    (hLower : ∀ k : ℕ, 0 < k → ∀ᶠ n in atTop,
      1-C/(k:ℝ) ≤ ∑ l ∈ Finset.range k, (w n l)^2) :
    ∃ u : ℕ→ℝ, ∃ φ : ℕ→ℕ, StrictMono φ ∧
      (∀ k, Tendsto (fun n=>w (φ n) k) atTop (𝓝 (u k))) ∧
      HasSum (fun k=>(u k)^2) 1 := by
  let B : Set (ℕ→ℝ) := {x | ∀ k, x k∈Set.Icc (-1:ℝ) 1}
  have hB : IsCompact B :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hMem (n : ℕ) : w n ∈ B := by
    intro k
    have hk : k ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
    have hp := (Finset.single_le_sum (f:=fun l => (w n l)^2)
      (fun l _=>sq_nonneg (w n l)) hk).trans (hUpper n (k+1))
    have e : (|w n k|)^2 ≤ (1:ℝ)^2 := by simpa [sq_abs] using hp
    exact abs_le.1 ((sq_le_sq₀ (abs_nonneg _) zero_le_one).1 e)
  obtain ⟨u,_,φ,hφ,ht⟩ := hB.isSeqCompact hMem
  have hCoords (k : ℕ) : Tendsto (fun n=>w (φ n) k) atTop (𝓝 (u k)) :=
    tendsto_pi_nhds.1 ht k
  have hp (k : ℕ) : Tendsto (fun n=>∑ l ∈ Finset.range k,(w (φ n) l)^2)
      atTop (𝓝 (∑ l ∈ Finset.range k,(u l)^2)) :=
    tendsto_finsetSum _ (fun l _=>(hCoords l).pow 2)
  have hu₁ (k : ℕ) : (∑ l ∈ Finset.range k,(u l)^2) ≤ 1 :=
    le_of_tendsto (hp k) (Eventually.of_forall fun n=>hUpper (φ n) k)
  have hu₀ (k : ℕ) (hk : 0 < k) : 1-C/(k:ℝ) ≤ ∑ l ∈ Finset.range k,(u l)^2 :=
    ge_of_tendsto (hp k) (hφ.tendsto_atTop.eventually (hLower k hk))
  have hsum := summable_of_sum_range_le (fun i=>sq_nonneg (u i)) hu₁
  have hsum_le := hsum.tsum_le_of_sum_range_le hu₁
  have hInv : Tendsto (fun k : ℕ=>(k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hOne : Tendsto (fun k : ℕ=>1-C/(k:ℝ)) atTop (𝓝 (1:ℝ)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1:ℝ))).sub (hInv.const_mul C)
  have hsum_ge : 1 ≤ ∑' k,(u k)^2 := by
    apply le_of_tendsto_of_tendsto hOne hsum.tendsto_sum_tsum_nat
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact hu₀ k hk
  have hEq := le_antisymm hsum_le hsum_ge
  exact ⟨u,φ,hφ,hCoords,hEq ▸ hsum.hasSum⟩

#print axioms number_prefix_normalized_compactness
end SAQG.Full.Dynamics.DoubleArm
