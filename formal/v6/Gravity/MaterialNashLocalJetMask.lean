import Gravity.MaterialNashOpenJetTube

/-! Rational native coefficients only need their regular denominator
domain where the fixed outer cutoff can see them. Periodic placeholders
outside the mask need not be physically registered or regular. -/
noncomputable section
open Set Function UnitAddTorus
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ}
local notation "ι" => Fin (d+1)
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem original_open_low_grade_keeps_jet_regular_on_mask
    (background : TorusChannels ι J) (word : J→List ι) (pick : J→I)
    (order b : ℕ) (O : ∀ j,(word j).length≤order) (OB : order≤b)
    (S : Set (Torus ι)) (SC : IsCompact S) (U : Set (J→ℝ)) (UO : IsOpen U)
    (HU : ∀ z∈S,(fun j=>(background j z).re)∈U) :
    ∃ r>0,∃ K : Set (J→ℝ),IsCompact K ∧ K⊆U ∧
      ∀ x : RapidChannels ι I,srGrade b 0 x<r →
        ∀ z,torusWrap z∈S → realJetReadout (affinePhysicalJet background word pick x) z∈K := by
  let B : Torus ι→(J→ℝ) := fun z j=>(background j z).re
  let K₀ := B '' S
  have C : IsCompact K₀ := SC.image (continuous_pi fun j=>
    Complex.continuous_re.comp (background j).continuous)
  have KU : K₀⊆U := by rintro _ ⟨x,hx,rfl⟩; exact HU x hx
  obtain ⟨η,η₀,E⟩ := C.exists_cthickening_subset_open UO KU
  let P := (2*Real.pi)^order
  have P₀ : 0<P := by dsimp [P]; positivity [Real.pi_pos]
  let r := η/P
  refine ⟨r,div_pos η₀ P₀,Metric.cthickening η K₀,C.cthickening,E,?_⟩
  intro x X z Z
  let y := realJetReadout background z
  have Y : y∈K₀ := ⟨torusWrap z,Z,rfl⟩
  apply Metric.mem_cthickening_of_dist_le _ y η K₀ Y
  rw [dist_eq_norm]
  have H := original_affine_physical_jet_point_margin background word pick order b O OB x z
  exact H.trans (by
    have V := mul_lt_mul_of_pos_left X P₀
    have Q : P*r=η := by dsimp only [r]; field_simp
    exact le_of_lt (Q ▸ V))

theorem original_masked_regular_finite_jet_tame
    (χ : SmoothTorusField d)
    (background : TorusChannels ι J) (BG : channelsRapid background)
    (word : J→List ι) (pick : J→I) (order : ℕ) (O : ∀ j,(word j).length≤order)
    (U : Set (J→ℝ)) (UO : IsOpen U) (G : (J→ℝ)→ℂ) (HG : ContDiffOn ℝ ∞ G U)
    (HU : ∀ z∈tsupport χ.val,(fun j=>(background j z).re)∈U)
    (b bOut loss : ℕ) (h₁ : 1+order≤b)
    (h₂ : bOut+2*(d+1)+1+order≤b+loss) :
    ∃ r>0,∃ a : RapidChannels ι I→C(Torus ι,ℂ),∃ C : ℕ→ℝ,
      (∀ k,0≤C k) ∧ ∀ x : RapidChannels ι I,srGrade b 0 x<r →
        TorusRapid (a x) ∧
        (∀ z,torusLift (a x) z=torusLift χ.val z*
          G (realJetReadout (affinePhysicalJet background word pick x) z)) ∧
        ∀ k,torusGrade (bOut+k) (a x)≤C k*(1+srGrade b (k+loss) x) := by
  let M := tsupport χ.val
  have MC : IsCompact M := isClosed_closure.isCompact
  have ob : order≤b := by omega
  obtain ⟨r,r₀,K,KC,KU,KR⟩ := original_open_low_grade_keeps_jet_regular_on_mask
    background word pick order b O ob M MC U UO HU
  obtain ⟨V,_,KV,_,G₀,S₀,Eq₀⟩ := original_compact_jet_smooth_extension K U KC UO KU G HG
  obtain ⟨s,s₀,K',K'C,K'U,K'R⟩ := original_open_low_grade_keeps_actual_jet_regular
    background word pick order b O ob univ isOpen_univ (fun _=>mem_univ _)
  obtain ⟨G',S',C',C'₀,H'⟩ := original_affine_physical_jet_coefficient_tame
    background BG word pick order O K' univ K'C isOpen_univ K'U G₀ S₀.contDiffOn
    b bOut loss h₁ h₂ s s₀.le K'R
  let m := min r s
  let b' (x : RapidChannels ι I) :=
    smoothPeriodicSuperposition G' S'.continuous (affinePhysicalJet background word pick x)
  let a (x : RapidChannels ι I) := χ.val*b' x
  let C (k : ℕ) := (2:ℝ)^(bOut+k+1)*torusGrade (bOut+k) χ.val*C' k
  have Rχ : TorusRapid χ.val :=
    actual_classical_torus_has_all_spectral_grades χ.val χ.property
  have χ₀ (k : ℕ) : 0≤torusGrade k χ.val := tsum_nonneg (torusGradeTerm_nonneg _ _)
  refine ⟨m,lt_min r₀ s₀,a,C,fun k=>mul_nonneg
    (mul_nonneg (by positivity) (χ₀ _)) (C'₀ k),?_⟩
  intro x X
  have rX := X.trans_le (min_le_left r s)
  have sX := X.trans_le (min_le_right r s)
  have HR : TorusRapid (b' x) := (H' x sX 0).1
  have LR := (H' x sX 0).2.1
  have AH (q : ℕ) := actual_torus_tame_product q χ.val (b' x) Rχ HR
  refine ⟨fun q=>(AH q).1,?_,?_⟩
  · intro z
    change torusLift χ.val z*torusLift (b' x) z=_
    rw [congrFun LR z]
    by_cases h : torusWrap z∈M
    · change torusLift χ.val z*G₀ _=_
      rw [Eq₀ (KV (KR x rX z h))]
    · have Z : χ.val (torusWrap z)=0 := Function.notMem_support.mp
        (fun hz=>h (subset_tsupport _ hz))
      change χ.val (torusWrap z)*_=χ.val (torusWrap z)*_
      rw [Z,zero_mul,zero_mul]
  · intro k
    let q := bOut+k
    have T := (H' x sX k).2.2
    have Q₀ : 0≤torusGrade q (b' x) := tsum_nonneg (torusGradeTerm_nonneg _ _)
    have Wχ := torus_grade_mono 0 q (Nat.zero_le _) _ Rχ
    have W := torus_grade_mono 0 q (Nat.zero_le _) _ HR
    refine (AH q).2.trans ?_
    calc
      _ ≤ (2:ℝ)^q*(torusGrade q χ.val*torusGrade q (b' x)+
          torusGrade q χ.val*torusGrade q (b' x)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left W (χ₀ _))
          (mul_le_mul_of_nonneg_right Wχ Q₀)) (by positivity)
      _ = ((2:ℝ)^(q+1)*torusGrade q χ.val)*torusGrade q (b' x) := by rw [pow_succ]; ring
      _ ≤ ((2:ℝ)^(q+1)*torusGrade q χ.val)*(C' k*(1+srGrade b (k+loss) x)) :=
        mul_le_mul_of_nonneg_left T (by positivity [χ₀ q])
      _ = _ := by dsimp only [C,q]; ring

#print axioms original_open_low_grade_keeps_jet_regular_on_mask
#print axioms original_masked_regular_finite_jet_tame
end SAQG.Sections.Gravity.MaterialNash
