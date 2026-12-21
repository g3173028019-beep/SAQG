import Dynamics.RingPairSupportCeiling
import Mathlib.Tactic

/-! If the original finite body has two distinct visible levels on the
physical exposure, the original measured pair necessarily allocates
strictly positive mass to a genuine unequal pair. -/
noncomputable section
open Matrix MeasureTheory Set ProbabilityTheory SAQG.Quantum
open scoped ENNReal
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ringOffDiagonal : Set (ℝ×ℝ) := {q | q.1 ≠ q.2}

theorem ring_off_diagonal_measurable : MeasurableSet ringOffDiagonal :=
  (measurableSet_eq_fun measurable_fst measurable_snd).compl

theorem ring_loaded_level_atom_visible (S : SpectralPort ι) (B : ℝ) (c : LoadRange B) (i : ι)
    (hi : 0 < (loadedPort S c.val c.property.1).p i) :
    0 < loadedLevelLaw S B c {(loadedPort S c.val c.property.1).mass i} := by
  let P := loadedPort S c.val c.property.1
  change 0 < (∑ j, ENNReal.ofReal (P.p j) • Measure.dirac (P.mass j)) {P.mass i}
  rw [← Measure.sum_fintype,Measure.sum_apply _ (measurableSet_singleton _),tsum_fintype]
  have H : ENNReal.ofReal (P.p i) ≤
      ∑ j, (ENNReal.ofReal (P.p j) • Measure.dirac (P.mass j)) {P.mass i} := by
    have hS := Finset.single_le_sum
      (f:=fun j => (ENNReal.ofReal (P.p j) • Measure.dirac (P.mass j)) ({P.mass i} : Set ℝ))
      (fun j (_ : j ∈ Finset.univ) => zero_le) (Finset.mem_univ i)
    simpa only [Measure.smul_apply,smul_eq_mul, Measure.dirac_apply_of_mem (mem_singleton _),mul_one] using hS
  exact (ENNReal.ofReal_pos.mpr hi).trans_le H

theorem ring_loaded_two_visible_pair (S : SpectralPort ι) (B : ℝ) (c : LoadRange B)
    (i j : ι) (hi : 0 < (loadedPort S c.val c.property.1).p i)
    (hj : 0 < (loadedPort S c.val c.property.1).p j)
    (hne : (loadedPort S c.val c.property.1).mass i ≠ (loadedPort S c.val c.property.1).mass j) :
    0 < ((loadedLevelLaw S B c).prod (loadedLevelLaw S B c)) ringOffDiagonal := by
  let P := loadedPort S c.val c.property.1
  have := loadedLevelLaw_probability S B c
  have hS : ({P.mass i} : Set ℝ) ×ˢ ({P.mass j} : Set ℝ) ⊆ ringOffDiagonal := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    rw [mem_singleton_iff] at hu hv
    change u = P.mass i at hu
    change v = P.mass j at hv
    change u ≠ v
    rw [hu,hv]
    exact hne
  refine lt_of_lt_of_le ?_ (measure_mono (μ:= (loadedLevelLaw S B c).prod (loadedLevelLaw S B c)) hS)
  rw [Measure.prod_prod]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (ring_loaded_level_atom_visible S B c i hi).ne'
    (ring_loaded_level_atom_visible S B c j hj).ne')

set_option maxHeartbeats 900000 in
theorem ring_original_visible_pair_nonzero (S : SpectralPort ι) (x a b : ℝ)
    (hEx : exposureMeasure a b Set.univ ≠ 0)
    (hvis : ∀ᵐ q ∂exposureMeasure a b,
      let B := max 0 (x+a+b)
      let c := clippedLoad x B (le_max_left _ _) q
      let P := loadedPort S c.val c.property.1
      ∃ i j, 0 < P.p i ∧ 0 < P.p j ∧ P.mass i ≠ P.mass j) :
    ringPhysicalPairMeasure S x a b {q : ResolvedPair | q.1.1 ≠ q.1.2} ≠ 0 := by
  have hν : 0 < ringPairBaseMeasure S x a b ringOffDiagonal := by
    unfold ringPairBaseMeasure
    rw [Measure.bind_apply ring_off_diagonal_measurable (Kernel.aemeasurable _)]
    let g := fun q => ringPairBaseKernel S x a b q ringOffDiagonal
    have hm : Measurable g := (ringPairBaseKernel S x a b).measurable_coe ring_off_diagonal_measurable
    rw [lintegral_pos_iff_support hm]
    have hV : ∀ᵐ q ∂exposureMeasure a b, q ∈ Function.support g := by
      filter_upwards [hvis] with q hq
      obtain ⟨i,j,hi,hj,hne⟩ := hq
      change ringPairBaseKernel S x a b q ringOffDiagonal ≠ 0
      unfold ringPairBaseKernel
      rw [Kernel.comap_apply,Kernel.prod_apply]
      exact (ring_loaded_two_visible_pair S _ _ i j hi hj hne).ne'
    have H : ∀ᵐ q ∂exposureMeasure a b, q ∈ Function.support g ↔ q ∈ (univ : Set (ℝ×ℝ)) :=
      hV.mono fun q hq => ⟨fun _ => mem_univ q,fun _ => hq⟩
    rwa [measure_congr H,pos_iff_ne_zero]
  rw [ring_pair_fraction_product]
  have hS : {q : ResolvedPair | q.1.1 ≠ q.1.2} = ringOffDiagonal ×ˢ (Set.univ : Set ℝ) := by
    ext q; simp [ringOffDiagonal]
  have := parameter_probability
  rw [hS,Measure.prod_prod,parameter_probability.measure_univ,mul_one]
  exact hν.ne'

#print axioms ring_loaded_level_atom_visible
#print axioms ring_loaded_two_visible_pair
#print axioms ring_original_visible_pair_nonzero
end SAQG.Full.Dynamics
