import Causal.Refinement
import Causal.Section12MomentumEcho

/-! Original §36 return experiment (ll. 9404–9413) connected to the genuine
§12 height clock and the actual spectral kick on the reduced L² Hilbert space.
Time here is the refined clock, not the one-step unrefined width. -/
noncomputable section
open Set MeasureTheory
namespace SAQG.Sections.Conclusion
open SAQG.Causal SAQG.Causal.Section12
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem height_rate_pos {C a E Z p : ℝ} (hC : 0<C)
    (ha : 0<a) (hE : 0<E) (hZ : 0≤Z) (hp : 0<p) :
    0<heightRate C a E Z p := by unfold heightRate; positivity

private theorem height_interval_pos {C a E Z x y : ℝ} (hC : 0<C)
    (ha : 0<a) (hE : 0<E) (hZ : 0≤Z) (hx : 0<x) (xy : x<y) :
    0<refinedInterval C a E Z x y := by
  let m : ℝ → ℝ := heightRate C a E Z
  have M : ContinuousOn m (Icc x y) :=
    (rate_contOn ha hE).mono (fun _ hn => hx.trans_le hn.1)
  have R : (∫ p in x..y, (0:ℝ))<∫ p in x..y,m p :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt xy
      continuousOn_const M
      (fun p hp => (height_rate_pos hC ha hE hZ (hx.trans_le hp.1.le)).le)
      ⟨x,left_mem_Icc.mpr xy.le,height_rate_pos hC ha hE hZ hx⟩
  simpa only [refinedInterval,m,intervalIntegral.integral_zero] using R

theorem original_refined_clock_scale (C a E Z x y : ℝ) :
    refinedInterval C a E Z x y=C*refinedInterval 1 a E Z x y := by
  unfold refinedInterval
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p _
  unfold heightRate
  ring

theorem original_unique_geometric_clock_midcut {a E Z x y : ℝ}
    (ha : 0<a) (hE : 0<E) (hZ : 0≤Z) (hx : 0<x) (xy : x<y) :
    ∃! m : ℝ, m∈Ioo x y ∧
      refinedInterval 1 a E Z x m=refinedInterval 1 a E Z m y := by
  let T := refinedInterval 1 a E Z x
  have C : ContinuousOn T (Icc x y) := fun p hp =>
    (refined_tangent ha hE hx (hx.trans_le hp.1)).continuousAt.continuousWithinAt
  have X : T x=0 := by simp [T,refinedInterval]
  have Y : 0<T y := height_interval_pos zero_lt_one ha hE hZ hx xy
  have B : T y/2∈Icc (T x) (T y) := by rw [X]; constructor <;> linarith
  obtain ⟨m,hm,J⟩ := intermediate_value_Icc xy.le C B
  have hm₁ : x<m := lt_of_le_of_ne hm.1 (by
    intro eq
    rw [←eq,X] at J
    linarith)
  have hm₂ : m<y := lt_of_le_of_ne hm.2 (by
    intro eq
    rw [eq] at J
    linarith)
  have K : T m+refinedInterval 1 a E Z m y=T y :=
    refined_adds ha hE hx (hx.trans hm₁) (hx.trans xy)
  refine ⟨m,⟨⟨hm₁,hm₂⟩,?_⟩,?_⟩
  · change T m=_
    linarith
  · intro n hn
    have N : T n+refinedInterval 1 a E Z n y=T y :=
      refined_adds ha hE hx (hx.trans hn.1.1) (hx.trans xy)
    have L : T n=T m := by
      have E' := hn.2
      change T n=_ at E'
      linarith
    rcases lt_trichotomy n m with L'| M' | P'
    · have V := height_interval_pos zero_lt_one ha hE hZ (hx.trans hn.1.1) L'
      have A : T n+refinedInterval 1 a E Z n m=T m :=
        refined_adds ha hE hx (hx.trans hn.1.1) (hx.trans hm₁)
      linarith
    · exact M'
    · have V := height_interval_pos zero_lt_one ha hE hZ (hx.trans hm₁) P'
      have A : T m+refinedInterval 1 a E Z m n=T n :=
        refined_adds ha hE hx (hx.trans hm₁) (hx.trans hn.1.1)
      linarith

/-- The early, middle and final cuts are selected before (F) is supplied.
For every positive coupling, the same forward placement gives the literal
coherent return on every reduced spectral wavefunction. -/
theorem original_geometry_places_same_charge_echo {a E Z x y B : ℝ}
    (ha : 0<a) (hE : 0<E) (hZ : 0≤Z) (hx : 0<x) (xy : x<y) (hB : 0<B) :
    ∃ m∈Ioo x y, ∀ F>0,
      let C := B/(2*F)
      let t := refinedInterval C a E Z x m
      0<t ∧ t=refinedInterval C a E Z m y ∧
      refinedInterval C a E Z x y=2*t ∧
      ∀ ħ I (_H : ħ≠0) (ψ : Wave),
        physicalPulse ħ I (refinedInterval C a E Z x y)
          (physicalPulse ħ (-2*I) t (physicalPulse ħ I 0 ψ))=chi ħ (-I^2*t)•ψ := by
  obtain ⟨m,⟨M,J⟩,_⟩ := original_unique_geometric_clock_midcut ha hE hZ hx xy
  refine ⟨m,M,?_⟩
  intro F HF C t
  have C₀ : 0<C := by unfold C; positivity
  have P : 0<t := height_interval_pos C₀ ha hE hZ hx M.1
  have Q : t=refinedInterval C a E Z m y := by
    change refinedInterval C a E Z x m=_
    rw [original_refined_clock_scale C a E Z x m,original_refined_clock_scale C a E Z m y,J]
  have A := refined_adds (C:=C) (Z:=Z) ha hE hx (hx.trans M.1) (hx.trans xy)
  change t+refinedInterval C a E Z m y=refinedInterval C a E Z x y at A
  have E' : refinedInterval C a E Z x y=2*t := by linarith
  refine ⟨P,Q,E',?_⟩
  intro ħ I H ψ
  rw [E']
  exact measured_pulse_echo ħ I t H ψ

#print axioms original_refined_clock_scale
#print axioms original_unique_geometric_clock_midcut
#print axioms original_geometry_places_same_charge_echo
end SAQG.Sections.Conclusion
