import Gravity.ReggePhysicalDeterminantTube
import Gravity.ReggeStrictLengthCircuit

/-! A common length-ball derivative bound on the actual finite signed
hinge circuit, composed from the checked physical wedges. Bounds are
derived from normalized Gram margins and the registered star size. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Metric Filter AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 900000

variable {I : Type} [Fintype I] {P : PhysicalNormalPlane}

def actualCircuitWedgeGramMap (X : I→PlaneIncidence P) (next : Equiv.Perm I)
    (a : ℝ) (i : I) : (I→EdgeData)→L[ℝ] WedgeGram :=
  (normalizedPhysicalGram (X i).after a (normalizedWedgeFrame P a (X i).ray (X (next i)).ray)).comp
    (ContinuousLinearMap.proj i)

def actualCircuitPhysicalGramDomain (X : I→PlaneIncidence P) (next : Equiv.Perm I)
    (a : ℝ) : Set (I→EdgeData) :=
  ⋂ i, (actualCircuitWedgeGramMap X next a i) ⁻¹' wedgeStrict

theorem actualCircuitPhysicalGramDomain_isOpen (X : I→PlaneIncidence P)
    (next : Equiv.Perm I) (a : ℝ) : IsOpen (actualCircuitPhysicalGramDomain X next a) :=
  isOpen_iInter_of_finite (fun i => isOpen_wedgeStrict.preimage (actualCircuitWedgeGramMap X next a i).continuous)

theorem actualNormalizedLengthDefect_eq_universal_sum (X : I→PlaneIncidence P)
    (next : Equiv.Perm I) (pos : I→Bool) (a : ℝ) (ha : a≠0) :
    actualNormalizedLengthDefect X next pos a=
      fun z => ∑ i : I,wedgeUniversal (pos i) (actualCircuitWedgeGramMap X next a i z) := by
  funext z
  unfold actualNormalizedLengthDefect
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (actual_wedge_eq_universal P (X i).after a ha (X i).ray (X (next i)).ray (pos i)) (z i)

theorem actualNormalizedLengthDefect_contDiffOn_physicalGram (X : I→PlaneIncidence P)
    (next : Equiv.Perm I) (pos : I→Bool) (a : ℝ) (ha : a≠0) (j : ℕ∞ω) :
    ContDiffOn ℝ j (actualNormalizedLengthDefect X next pos a)
      (actualCircuitPhysicalGramDomain X next a) := by
  rw [actualNormalizedLengthDefect_eq_universal_sum X next pos a ha]
  apply ContDiffOn.sum
  intro i _
  apply ((wedgeUniversal_contDiffOn (pos i) j).comp_continuousLinearMap
    (actualCircuitWedgeGramMap X next a i)).mono
  intro z hz
  exact mem_iInter.mp hz i

theorem actualCircuitWedgeGramMap_norm_bound (X : I→PlaneIncidence P) (next : Equiv.Perm I)
    (a A : ℝ) (hA : 0≤A) (i : I)
    (hc : ∀ j k,‖a*(X i).after.directionCoeffs
      (normalizedWedgeFrame P a (X i).ray (X (next i)).ray j) k‖≤A) :
    ‖actualCircuitWedgeGramMap X next a i‖≤24*A^2 := by
  let L := normalizedPhysicalGram (X i).after a (normalizedWedgeFrame P a (X i).ray (X (next i)).ray)
  have hL : ‖L‖≤24*A^2 := normalizedPhysicalGram_norm (X i).after a A _ hA hc
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  change ‖L (z i)‖≤_
  exact (L.le_opNorm _).trans (mul_le_mul hL (norm_le_pi_norm z i) (norm_nonneg _) (by positivity))

theorem actual_circuit_uniform_physical_Gram_taylor_ball
    (C μ A : ℝ) (hμ : 0<μ) (hA : 0≤A) :
    ∃ δ : ℝ,0<δ ∧ ∀ j : ℕ,∃ B : ℝ,0≤B ∧
      ∀ {I : Type} [Fintype I] {P : PhysicalNormalPlane} (X : I→PlaneIncidence P)
        (next : Equiv.Perm I) (pos : I→Bool) (a : ℝ) (_ha : a≠0) (flat : I→EdgeData),
      (∀ i,actualCircuitWedgeGramMap X next a i flat∈compactWedgeClass C μ) →
      (∀ i k l,‖a*(X i).after.directionCoeffs (normalizedWedgeFrame P a (X i).ray
        (X (next i)).ray k) l‖≤A) →
      ∀ z∈closedBall flat δ,z∈actualCircuitPhysicalGramDomain X next a ∧
      ‖iteratedFDeriv ℝ j (actualNormalizedLengthDefect X next pos a) z‖≤(Fintype.card I:ℝ)*B := by
  obtain ⟨r₀,hr₀,hS₀,hB₀⟩ := compactWedgeClass_uniform_ambient C μ hμ false
  obtain ⟨r₁,hr₁,hS₁,hB₁⟩ := compactWedgeClass_uniform_ambient C μ hμ true
  let r := min r₀ r₁
  let K := 24*A^2
  let δ := r/(1+K)
  have hK : 0≤K := by dsimp [K]; positivity
  have hr : 0<r := lt_min hr₀ hr₁
  refine ⟨δ,div_pos hr (by positivity),?_⟩
  intro j
  obtain ⟨B₀,hB₀',H₀⟩ := hB₀ j
  obtain ⟨B₁,hB₁',H₁⟩ := hB₁ j
  let B := (max B₀ B₁)*K^j
  have hB : 0≤B := mul_nonneg (hB₀'.trans (le_max_left _ _)) (pow_nonneg hK _)
  refine ⟨B,hB,?_⟩
  intro I hI P X next pos a ha flat hbase hcoef z hz
  let L (i : I) := actualCircuitWedgeGramMap X next a i
  have hL (i : I) : ‖L i‖≤K := actualCircuitWedgeGramMap_norm_bound X next a A hA i (hcoef i)
  have hnear : ‖z-flat‖≤δ := mem_closedBall.1 hz
  have hδ : K*δ≤r := by
    dsimp only [δ]
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0<1+K)]
    linarith
  have hthick (i : I) : L i z∈cthickening r (compactWedgeClass C μ) := by
    apply mem_cthickening_of_dist_le _ (L i flat) _ _ (hbase i)
    rw [dist_eq_norm,←map_sub]
    exact ((L i).le_opNorm _).trans ((mul_le_mul (hL i) hnear (norm_nonneg _) hK).trans hδ)
  have hh₀ (i : I) := (cthickening_mono (min_le_left r₀ r₁) _) (hthick i)
  have hh₁ (i : I) := (cthickening_mono (min_le_right r₀ r₁) _) (hthick i)
  have hstrict (i : I) : L i z∈wedgeStrict := hS₀ (hh₀ i)
  have H (i : I) : ‖iteratedFDeriv ℝ j (wedgeUniversal (pos i) ∘ L i) z‖≤B := by
    apply wedgeUniversal_iteratedFDeriv_bound (L i) (pos i) z j (hstrict i) (max B₀ B₁) K _ (hL i)
    cases hp : pos i
    · exact (H₀ _ (hh₀ i)).trans (le_max_left _ _)
    · exact (H₁ _ (hh₁ i)).trans (le_max_right _ _)
  refine ⟨mem_iInter.2 hstrict,?_⟩
  have hd (i : I) : ContDiffAt ℝ j (wedgeUniversal (pos i) ∘ L i) z :=
    ((wedgeUniversal_contDiffOn (pos i) (j:ℕ∞ω)).comp_continuousLinearMap (L i)).contDiffAt
      ((isOpen_wedgeStrict.preimage (L i).continuous).mem_nhds (hstrict i))
  rw [actualNormalizedLengthDefect_eq_universal_sum X next pos a ha]
  change ‖iteratedFDeriv ℝ j (fun w => ∑ i : I,(wedgeUniversal (pos i) ∘ L i) w) z‖≤_
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => hd i)]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => H i)).trans_eq (by simp [nsmul_eq_mul]))

#print axioms actualNormalizedLengthDefect_contDiffOn_physicalGram
#print axioms actual_circuit_uniform_physical_Gram_taylor_ball
end
end SAQG.Sections.Gravity.ReggeInterpolation
