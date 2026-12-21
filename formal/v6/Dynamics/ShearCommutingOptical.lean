import Dynamics.ShearCommutingBoundaryRegular
import Dynamics.ShearCommutingInverse
import Dynamics.ShearOpticalGeneric
import Dynamics.ShearRetardedGeneric

/-! The original diagonal physical K and its positive released N obey
the optical density law on the whole open cut above the first threshold.
Every proof step uses the same actual diagonal guide measure, and the
source factor M is included exactly once. This module does not assert
absence of a separate threshold atom without a threshold-edge proof. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter SAQG.Release SAQG.Release.MeasuredTimelike
open SAQG.Release.ReleasedMeasureUnique
open SAQG.Full.Dynamics.ShearRetardedGeneric SAQG.Full.Dynamics.ShearOpticalGeneric
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 960000

private theorem commuting_clamped_complex_eq (P : PositiveShearMeasure) (z : ℂ) :
    clampedComplex P (32*Real.pi^2) z=commutingClampedComplex P z := by
  unfold clampedComplex commutingClampedComplex pairResponseComplex
  rw [integral_const_mul]
  ring

private theorem commuting_clamped_euclidean (P : PositiveShearMeasure) (z : ℝ) :
    clampedComplex P (32*Real.pi^2) (z:ℂ)=(z*P.response z:ℝ) := by
  rw [commuting_clamped_complex_eq,commutingClampedComplex,pairResponseComplex_euclidean,
    div_self (show (32*Real.pi^2:ℝ)≠0 by positivity),mul_one]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem actual_commuting_positive_retarded (m : ι→ℝ) (M x a b δ : ℝ)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (G : ∀ i,δ≤m i) :
    let P := commutingPhysicalShear m M x a b δ M0.le X D G
    let F := commutingGuideF m M x a b
    0<F ∧ ∃ N : Measure ℝ, (∀ᵐ s ∂N,4*δ≤s) ∧
      RetardedPresentation P (32*Real.pi^2) F N := by
  intro P F
  obtain ⟨F0,N,NG,E⟩ := actual_commuting_released_positive_no_compliance m M x a b δ M0 X A B D G
  have H : ∀ᵐ s ∂N,0≤s := NG.mono (fun _ h=> (by positivity : 0≤4*δ).trans h)
  exact ⟨F0,N,NG,shear_retarded_from_actual_euclidean P (32*Real.pi^2) F F0 N H
    (fun z=>z*P.response z) (fun z _=>commuting_clamped_euclidean P z) E⟩

omit [Nonempty ι] in
theorem actual_commuting_physical_open_optical (m : ι→ℝ) (M x a b δ hi : ℝ)
    (i : ι) (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (G : ∀ i,δ≤m i)
    (N : Measure ℝ) (H : 4*(m i+x)<hi) :
    let P := commutingPhysicalShear m M x a b δ M0.le X D G
    let F := commutingGuideF m M x a b
    let lo := 4*(m i+x)
    let p := printedCommutingRep m M x a b
    let lip := bandLip p (32*Real.pi^2) lo hi
    0<F → RetardedPresentation P (32*Real.pi^2) F N →
      (∀ s∈Ioo lo hi,N {s}=0) ∧
      N.restrict (Ioo lo hi)=(volume.restrict (Ioo lo hi)).withDensity
        (fun s=>ENNReal.ofReal (printedCommutingRho m M x a b s/(2*Real.pi*Complex.normSq (lip s)))) := by
  intro P F lo p lip F0 NR
  have L : 0<lo := by unfold lo; linarith [G i]
  have O : OpenBand p lo hi :=
    ⟨L,H,fun s S=>printed_commuting_density_strict_open m M x a b s i M0 A B (L.trans S.1) S.1,
      fun l r hl _ _=>printed_commuting_weight_locally_lipschitz m M x a b l r (L.trans hl)⟩
  have lipH (s : ℝ) (S : s∈Ioo lo hi) :
      Tendsto (fun ε=>clampedComplex P (32*Real.pi^2) (Boundary.denominator s ε 0))
        (𝓝[>] (0:ℝ)) (𝓝 (lip s)) := by
    let r := bandRadius lo hi s
    have R : 0<r := half_pos (lt_min (sub_pos.2 S.1) (sub_pos.2 S.2))
    have U : 0<s-r := by
      have h := min_le_left (s-lo) (hi-s)
      unfold r bandRadius
      linarith [S.1]
    exact (actual_commuting_lower_lip m M x a b δ s r M0 X A.le B.le D G R U).1.congr'
      (.of_forall fun ε=>(commuting_clamped_complex_eq P _).symm)
  have rn := printed_commuting_rn_representative m M x a b δ M0 X A.le B.le D G
  obtain ⟨At,E⟩ := shear_open_band_measure P (32*Real.pi^2) F lo hi
    (by positivity) F0 N NR rn.1 p (printed_commuting_rep_measurable m M x a b) rn.2 O lipH
  refine ⟨At,E.trans ?_⟩
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) (s:=Ioo lo hi) measurableSet_Ioo] with s S
  have ss : 0<s := L.trans S.1
  have C : clampedPairAbsorption p (32*Real.pi^2) s=printedCommutingRho m M x a b s := by
    unfold clampedPairAbsorption p printedCommutingRep
    rw [ite_eq_left ss,div_self (show (32*Real.pi^2:ℝ)≠0 by positivity)]
    field_simp [ss.ne',Real.pi_ne_zero]
  simp only [bandDensity,C,lip]

omit [Nonempty ι] in
/-- One genuine released measure on the full open half-line, not a
new proportionality fit for each energy band. The endpoint itself
is deliberately not covered by this open-cut assertion. -/
theorem actual_commuting_physical_full_open_cut (m : ι→ℝ) (M x a b δ : ℝ)
    (i : ι) (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (G : ∀ i,δ≤m i)
    (N : Measure ℝ) :
    let P := commutingPhysicalShear m M x a b δ M0.le X D G
    let F := commutingGuideF m M x a b
    let lo := 4*(m i+x)
    let p := printedCommutingRep m M x a b
    let lip (s : ℝ) := pairLipValue p (32*Real.pi^2) s ((s-lo)/2)
    0<F → RetardedPresentation P (32*Real.pi^2) F N →
    N.restrict (Ioi lo)=(volume.restrict (Ioi lo)).withDensity
      (fun s=>ENNReal.ofReal (printedCommutingRho m M x a b s/(2*Real.pi*Complex.normSq (lip s)))) := by
  intro P F lo p lip F0 NR
  have L : 0<lo := by unfold lo; linarith [G i]
  let n := fun s=>ENNReal.ofReal (printedCommutingRho m M x a b s/(2*Real.pi*Complex.normSq (lip s)))
  let V := (volume : Measure ℝ).withDensity n
  let T (k : ℕ) := Ioo lo (lo+(k:ℝ)+1)
  have E (k : ℕ) : N.restrict (T k)=V.restrict (T k) := by
    let hi := lo+(k:ℝ)+1
    have H : lo<hi := by unfold hi; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have h := (actual_commuting_physical_open_optical m M x a b δ hi i M0 X A B D G N H F0 NR).2
    change N.restrict (T k)=_ at h
    rw [h,restrict_withDensity (by unfold T; exact measurableSet_Ioo)]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (s:=T k) measurableSet_Ioo] with s S
    let r := bandRadius lo hi s
    have R1 : 0<r := half_pos (lt_min (sub_pos.2 S.1) (sub_pos.2 S.2))
    have R0 : 0<s-r := by
      have h := min_le_left (s-lo) (hi-s)
      unfold r bandRadius
      linarith [S.1]
    have W1 : 0<(s-lo)/2 := half_pos (sub_pos.2 S.1)
    have W0 : 0<s-(s-lo)/2 := by linarith [S.1]
    let _ : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    have Z : bandLip p (32*Real.pi^2) lo hi s=lip s :=
      tendsto_nhds_unique
        (actual_commuting_lower_lip m M x a b δ s r M0 X A.le B.le D G R1 R0).1
        (actual_commuting_lower_lip m M x a b δ s ((s-lo)/2) M0 X A.le B.le D G W1 W0).1
    unfold n
    change _ = ENNReal.ofReal (printedCommutingRho m M x a b s/(2*Real.pi*Complex.normSq (lip s)))
    rw [←Z]
  have U : (⋃ k,T k)=Ioi lo := by
    ext s
    constructor
    · intro S
      obtain ⟨k,H⟩ := mem_iUnion.1 S
      exact H.1
    · intro S
      obtain ⟨k,H⟩ := exists_nat_gt (s-lo)
      exact mem_iUnion.2 ⟨k,⟨S,by linarith⟩⟩
  have Di : Directed (·⊆·) T := by
    intro i j
    refine ⟨max i j,?_ ,?_⟩
    · apply Ioo_subset_Ioo le_rfl
      have h := Nat.cast_le (α:=ℝ).mpr (le_max_left i j)
      linarith
    · apply Ioo_subset_Ioo le_rfl
      have h := Nat.cast_le (α:=ℝ).mpr (le_max_right i j)
      linarith
  change N.restrict (Ioi lo)=(volume.restrict (Ioi lo)).withDensity n
  rw [←restrict_withDensity measurableSet_Ioi,←U]
  ext A hA
  rw [Measure.restrict_iUnion_apply_eq_iSup Di hA,Measure.restrict_iUnion_apply_eq_iSup Di hA]
  change (⨆ i,(N.restrict (T i)) A)=⨆ i,(V.restrict (T i)) A
  simp_rw [E]

#print axioms actual_commuting_positive_retarded
#print axioms actual_commuting_physical_open_optical
#print axioms actual_commuting_physical_full_open_cut
end
end SAQG.Full.Dynamics
