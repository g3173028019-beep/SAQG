import Gravity.ReggeAdaptivePhysicalTwoScale

/-! Local charts cover only the support of the physical test. The
zero-test branch makes no claim about an exterior star, incidence,
or chart. A dummy algebraic zero summand adapts this exact finite
localization to the original global finite-sum packing interface. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1300000

variable {Q T E H : ℕ→Type} [∀ n,Fintype (H n)]

def actual_radius_comparison_from_effective_local_partition
    (R : PhysicalFiniteRefinement Q T E H) (z : ∀ n,H n→Ref 2)
    (φ : Coord→ℝ) (density : ∀ n,H n→ℝ)
    (r B L Ccont bulk : ℝ) (hB : 0≤B) (hL : 0≤L)
    {J : Type} [Fintype J] (ρ : J→Coord→ℝ) (linear : J→(n : ℕ)→H n→ℝ)
    (limits : J→ℝ) (positive : ∀ j x,0≤ρ j x)
    (partition : ∀ x,φ x≠0→∑ j : J,ρ j x=1)
    (localRemainder : ∀ᶠ n in atTop,∀ j h,ρ j (R.hingeSample z n h)*φ (R.hingeSample z n h)≠0 →
      |density n h-linear j n h|≤B*r^2*(L*(R.registry n).localHingeScale h)^4)
    (chartWeak : ∀ j,Tendsto
      (fun n=>∑ h : H n,ρ j (R.hingeSample z n h)*φ (R.hingeSample z n h)*linear j n h)
      atTop (𝓝 (limits j)))
    (continuumRemainder : |(∑ j : J,limits j)-bulk|≤Ccont*r^2) :
    AdaptiveRadiusComparison R z φ density r B L Ccont bulk := by
  classical
  let w : Option J→Coord→ℝ := fun j x=>
    match j with
    | none => if φ x=0 then 1 else 0
    | some i => if φ x=0 then 0 else ρ i x
  let l : Option J→(n : ℕ)→H n→ℝ := fun j=>j.elim density linear
  let c : Option J→ℝ := fun j=>j.elim 0 limits
  have Weight (j : J) (x : Coord) : w (some j) x*φ x=ρ j x*φ x := by
    by_cases Z : φ x=0 <;> simp [w,Z]
  have Zero (x : Coord) : w none x*φ x=0 := by
    by_cases Z : φ x=0 <;> simp [w,Z]
  refine ⟨Option J,inferInstance,w,fun _=>L,l,c,?_,?_,fun _=>hL,fun _=>le_rfl,?_,?_,?_⟩
  · intro j n h
    cases j <;> by_cases Z : φ (R.hingeSample z n h)=0 <;> simp [w,Z,positive]
  · intro n h
    rw [Fintype.sum_option]
    let x := R.hingeSample z n h
    change w none x+(∑ j : J,w (some j) x)=1
    by_cases hx : φ x=0
    · simp [w,hx]
    · simpa [w,hx] using partition x hx
  · filter_upwards [localRemainder] with n H j h hp
    cases j with
    | none =>
      change |density n h-density n h|≤_
      rw [sub_self,abs_zero]
      exact mul_nonneg (mul_nonneg hB (sq_nonneg r)) (by positivity)
    | some j =>
      let x := R.hingeSample z n h
      have hx : φ x≠0 := by
        intro e
        simp [w,x,e] at hp
      have hj : 0<ρ j x := by
        change 0<w (some j) x at hp
        simpa [w,hx] using hp
      exact H j h (mul_ne_zero hj.ne' hx)
  · intro j
    cases j with
    | none =>
      have E : (fun n=>∑ h : H n,w none (R.hingeSample z n h)*φ (R.hingeSample z n h)*l none n h)
          =(fun _ : ℕ=>0) := by
        funext n
        simp only [Zero,zero_mul,Finset.sum_const_zero]
      rw [E]
      exact tendsto_const_nhds
    | some j =>
      simpa only [Weight,l,c,Option.elim_some] using chartWeak j
  · rw [Fintype.sum_option]
    simpa [c] using continuumRemainder

#print axioms actual_radius_comparison_from_effective_local_partition
end
end SAQG.Sections.Gravity.ReggeInterpolation
