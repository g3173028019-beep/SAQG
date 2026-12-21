import Gravity.IntrinsicKuhnLocalJets
import Gravity.CalibratedVariationBound
import Mathlib.Data.Finset.Max

/-! A finite set of common shape reference templates supplies uniform constants
independent of refinement. A separate exact registration ties the actual
history cells to these templates; no arbitrary-mesh classification is assumed. -/
namespace SAQG.Sections.Gravity.IntrinsicKuhnAngle
open Set AffineStar FlatDevelopedJet GeodesicRescaled RegisteredHingeArea
open scoped BigOperators ContDiff
noncomputable section

theorem finite_kuhn_common_jet_bounds {ι : Type} [Fintype ι]
    (G : ι → KuhnJetTemplate) (T : ℝ) :
    ∃ δ A B : ℝ, 0<δ ∧ 0≤A ∧ 0≤B ∧
      ∀ i a t, |a|≤δ → |t|≤T → ∀ j≤(3:ℕ),
        |iteratedDeriv j (fun u => scaledAreaWeight (G i).side (G i).test (a,u)) t|≤A*a^2 ∧
        |iteratedDeriv j (fun u => exactKuhnDefect (G i).chart (a,u)) t|≤B*a^2 := by
  classical
  have hD (p : ι × Fin 4) := exact_kuhn_defect_variation_jets
    (G p.1).chart (G p.1).strain (G p.1).first (G p.1).joint T p.2.val (Nat.le_of_lt_succ p.2.isLt)
  have hA (p : ι × Fin 4) := (G p.1).compact_weightedArea_variation_jets 1 T
    p.2.val (Nat.le_of_lt_succ p.2.isLt)
  choose ρ cb hρ hb hd using hD
  choose ca ha harea using hA
  let radii : Finset ℝ := insert 1 (Finset.univ.image ρ)
  have hradii : radii.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let δ := radii.min' hradii
  have hδ : 0<δ := by
    have hm : δ∈radii := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]; norm_num
    · obtain ⟨p,_,he⟩ := Finset.mem_image.mp h
      rw [←he]
      exact hρ p
  let A := ∑ p : ι×Fin 4, ca p
  let B := ∑ p : ι×Fin 4, cb p
  refine ⟨δ,A,B,hδ,Finset.sum_nonneg (fun p _ => ha p),Finset.sum_nonneg (fun p _ => hb p),?_⟩
  intro i a t hascale ht j hj
  let p : ι×Fin 4 := (i,⟨j,Nat.lt_succ_of_le hj⟩)
  have ha' : |a|≤1 := hascale.trans (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
  have hb' : |a|≤ρ p := hascale.trans
    (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ p))))
  have hca : ca p≤A := Finset.single_le_sum (fun k _ => ha k) (Finset.mem_univ p)
  have hcb : cb p≤B := Finset.single_le_sum (fun k _ => hb k) (Finset.mem_univ p)
  exact ⟨(harea p a (abs_le.mp ha') t (abs_le.mp ht)).trans (mul_le_mul_of_nonneg_right hca (sq_nonneg a)),
    (hd p a (abs_le.mp hb') t (abs_le.mp ht)).trans (mul_le_mul_of_nonneg_right hcb (sq_nonneg a))⟩

/-- Exact geometry registration of a sampled family. Each physical hinge's
same three computed signed squared lengths give its actual area, and its
computed cyclic intrinsic angles give the declared wedge defect. These are
geometric identities, not assumptions of smallness of their derivatives. -/
structure SampledKuhnRegistration {ι : Type} (G : ι → KuhnJetTemplate)
    (R : SampledHistory (K:=ℝ)) (L : LocalChartEstimates R) where
  template : ∀ n, R.H n → ι
  test_eq : ∀ n h t, R.test n t h = (G (template n h)).test (L.meshScale n,t)
  physical_scales : ∀ n h t i, ((G (template n h)).side i).scale (L.meshScale n,t) = L.meshScale n
  area_eq : ∀ n h t, (R.mesh n t).registeredArea h=
    triangleArea (actualPhysicalSides (G (template n h)).side (L.meshScale n,t))
  defect_eq : ∀ n h t, (R.wedges n t).defect h=exactKuhnDefect (G (template n h)).chart (L.meshScale n,t)
  time_branch : ∀ n h t, Strict (exactLengthFamily (G (template n h)).chart (L.meshScale n,t))

theorem SampledKuhnRegistration.actual_test_area {ι : Type} {G : ι → KuhnJetTemplate}
    {R : SampledHistory (K:=ℝ)} {L : LocalChartEstimates R}
    (Q : SampledKuhnRegistration G R L) (n : ℕ) (h : R.H n) :
    (fun t => R.test n t h*(R.mesh n t).registeredArea h) =
      fun t => scaledAreaWeight (G (Q.template n h)).side (G (Q.template n h)).test (L.meshScale n,t) := by
  funext t
  rw [Q.test_eq,Q.area_eq,(G (Q.template n h)).actual_area_at _ (Q.physical_scales n h t)]

/-- Actual calibrated sampled action on a transported fixed-incidence
family registered by finitely many Kuhn control templates. The geometric
cutoff scale and local constants are common to all refinements. The bulk
weak limit is separate, as is showing that an arbitrary admissible mesh
really admits such a finite registration. -/
theorem calibrated_finite_kuhn_variation {ι : Type} [Fintype ι]
    (G : ι → KuhnJetTemplate) (T : ℝ) :
    ∃ δ A B : ℝ, 0<δ ∧ 0≤A ∧ 0≤B ∧
      ∀ (R : SampledHistory (K:=ℝ)) (L : LocalChartEstimates R),
        0≤R.F →
        (∀ n t, (R.mesh n t).hinges=(R.mesh n 0).hinges) →
        (∀ n, |L.meshScale n|≤δ) → SampledKuhnRegistration G R L →
        (∀ n, ContDiff ℝ 3 (R.action n)) ∧
          ∀ n t, |t|≤T → |iteratedDeriv 3 (R.action n) t|≤
            8*((2*R.F*A)*B)*L.countConst := by
  obtain ⟨δ,A,B,hδ,hA,hB,h⟩ := finite_kuhn_common_jet_bounds G T
  refine ⟨δ,A,B,hδ,hA,hB,?_⟩
  intro R L hF hf hm Q
  have w (n : ℕ) (g : R.H n) : (fun t => (R.wedges n t).defect g) =
      fun t => exactKuhnDefect (G (Q.template n g)).chart (L.meshScale n,t) :=
    funext (Q.defect_eq n g)
  apply sampled_third_from_registered_area R L T A B hF hA hB hf
  · intro n g
    rw [Q.actual_test_area n g]
    exact (G (Q.template n g)).testAreaSlice_C3 (L.meshScale n)
  · intro n g
    rw [w]
    exact exact_kuhn_defect_slice_C3 (G (Q.template n g)).chart (L.meshScale n)
      (G (Q.template n g)).joint (Q.time_branch n g)
  · intro n g t ht j hj
    rw [Q.actual_test_area n g]
    exact (h (Q.template n g) (L.meshScale n) t (hm n) ht j hj).1
  · intro n g t ht j hj
    rw [w]
    exact (h (Q.template n g) (L.meshScale n) t (hm n) ht j hj).2

end
end SAQG.Sections.Gravity.IntrinsicKuhnAngle
