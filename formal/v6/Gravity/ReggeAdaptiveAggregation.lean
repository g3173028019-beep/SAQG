import Mathlib.Tactic

/-! Finite summation for a shape-regular *adaptive* physical
registration. A fixed upper scale does not bound the number of small
cells. The geometric input to this lemma is actual hinge ownership and
a local rescaled volume estimate, not a bound on total hinge count. -/
namespace SAQG.Gravity.ReggeAdaptiveAggregation
open scoped BigOperators

variable {H C : Type*} [Fintype H] [Fintype C] [DecidableEq C]

/-- Charge locally bounded hinge weights to their owning cells, with a
fixed local multiplicity. This is independent of the total mesh size. -/
theorem sum_le_owner_volume (owner : H → C) (w : H → ℝ) (V : C → ℝ)
    (k : ℕ) (c : ℝ) (hc : 0≤c) (hV : ∀ i, 0≤V i)
    (hf : ∀ h, w h≤c*V (owner h))
    (hK : ∀ i, ((Finset.univ : Finset H).filter (fun h => owner h=i)).card≤k) :
    (∑ h, w h) ≤ (k:ℝ)*c*(∑ i, V i) := by
  classical
  have maps : ∀ h ∈ (Finset.univ : Finset H), owner h ∈ (Finset.univ : Finset C) :=
    fun h _ => Finset.mem_univ (owner h)
  calc
    (∑ h, w h) =
        ∑ i : C, ∑ h ∈ (Finset.univ : Finset H).filter (fun h => owner h=i), w h :=
      (Finset.sum_fiberwise_of_maps_to maps w).symm
    _ ≤ ∑ i : C, (k:ℝ)*c*V i := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ ≤ ∑ h ∈ (Finset.univ : Finset H).filter (fun h => owner h=i), c*V i := by
          apply Finset.sum_le_sum
          intro h hh
          have he : owner h=i := (Finset.mem_filter.mp hh).2
          simpa only [he] using hf h
        _ = (((Finset.univ : Finset H).filter (fun h => owner h=i)).card:ℝ)*(c*V i) := by
          simp
        _ ≤ (k:ℝ)*(c*V i) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hK i) (mul_nonneg hc (hV i))
        _ = (k:ℝ)*c*V i := by ring
    _ = _ := by rw [Finset.mul_sum]

/-- The mesh errors that vanish with the maximum local scale can be
summed even when arbitrarily tiny cells proliferate. -/
theorem adaptive_four_five (owner : H → C) (a : H → ℝ) (V : C → ℝ)
    (k : ℕ) (c A : ℝ) (hc : 0≤c) (hA : 0≤A)
    (ha : ∀ h, 0≤a h) (hAs : ∀ h, a h≤A) (hV : ∀ i, 0≤V i)
    (hf : ∀ h, (a h)^4≤c*V (owner h))
    (hK : ∀ i, ((Finset.univ : Finset H).filter (fun h => owner h=i)).card≤k) :
    (∑ h, (a h)^4) ≤ (k:ℝ)*c*(∑ i, V i) ∧
    (∑ h, (a h)^5) ≤ A*((k:ℝ)*c*(∑ i, V i)) := by
  have h4 := sum_le_owner_volume owner (fun h => (a h)^4) V k c hc hV hf hK
  refine ⟨h4, ?_⟩
  calc
    (∑ h, (a h)^5) ≤ ∑ h, A*(a h)^4 := by
      apply Finset.sum_le_sum
      intro h _
      rw [show (a h)^5=a h*(a h)^4 by ring]
      exact mul_le_mul_of_nonneg_right (hAs h) (pow_nonneg (ha h) _)
    _ = A*(∑ h, (a h)^4) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hA

/-- Sum the *actual supplied* locally weighted fourth-order remainder.
The patch radius r remains a common external localization scale. -/
theorem adaptive_weighted_error (owner : H → C) (a E : H → ℝ) (V : C → ℝ)
    (k : ℕ) (c B r : ℝ) (hc : 0≤c) (hB : 0≤B)
    (hV : ∀ i, 0≤V i)
    (hf : ∀ h, (a h)^4≤c*V (owner h))
    (hK : ∀ i, ((Finset.univ : Finset H).filter (fun h => owner h=i)).card≤k)
    (hLocal : ∀ h, |E h|≤(B*r^2)*(a h)^4) :
    |∑ h,E h| ≤ (B*r^2)*((k:ℝ)*c*(∑ i,V i)) := by
  have h4 := sum_le_owner_volume owner (fun h => (a h)^4) V k c hc hV hf hK
  calc
    |∑ h,E h| ≤ ∑ h, |E h| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h, (B*r^2)*(a h)^4 := Finset.sum_le_sum (fun h _ => hLocal h)
    _ = (B*r^2)*(∑ h,(a h)^4) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (mul_nonneg hB (sq_nonneg r))

#print axioms sum_le_owner_volume
#print axioms adaptive_four_five
#print axioms adaptive_weighted_error
end SAQG.Gravity.ReggeAdaptiveAggregation
