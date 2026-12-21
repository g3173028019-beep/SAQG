import Gravity.MaterialNashJetCompact
import Gravity.MaterialNashJetCorrection

/-! The actual input jet to a regular coefficient consists of its
fixed registered background and spatial derivatives of the current
field. The affine jet readback has quantitative low/high grades, so the
coefficient law gives one high factor on an entire low-grade ball. -/
noncomputable section
open Set Function UnitAddTorus
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

variable {d : ℕ}
local notation "ι" => Fin (d+1)
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def affinePhysicalJet (background : TorusChannels ι J)
    (word : J→List ι) (pick : J→I) (x : RapidChannels ι I) :
    TorusChannels ι J :=
  fun j=>background j+(actualTorusMixed (word j) (rapidCoordinate x (pick j))).val

theorem original_affine_physical_jet_grade (background : TorusChannels ι J)
    (BG : channelsRapid background)
    (word : J→List ι) (pick : J→I) (x : RapidChannels ι I) (order : ℕ)
    (O : ∀ j,(word j).length≤order)
    (q b l : ℕ) (L : q+order≤b+l) :
    let u := affinePhysicalJet background word pick x
    let C := (Fintype.card J:ℝ)*(2*Real.pi)^order
    channelsRapid u ∧ channelGrade 0 q u≤channelGrade 0 q background+C*srGrade b l x := by
  intro u C
  let X (j : J) := rapidCoordinate x (pick j)
  let D (j : J) := actualTorusMixed (word j) (X j)
  have R (j : J) := actual_torus_rapid_add_and_grade (background j) (D j).val (BG j)
    (actual_classical_torus_has_all_spectral_grades (D j).val (D j).property)
  have XH (j : J) : torusGrade (q+(word j).length) (X j).val≤srGrade b l x := by
    refine (torus_grade_mono (q+(word j).length) (b+l) (by have := O j; omega) _ (x.2 (pick j))).trans ?_
    unfold srGrade channelGrade
    exact Finset.single_le_sum (fun i _=>tsum_nonneg (torusGradeTerm_nonneg _ (x.1 i))) (Finset.mem_univ (pick j))
  have DH (j : J) : torusGrade q (D j).val≤(2*Real.pi)^order*srGrade b l x := by
    refine (actual_torus_mixed_grade_shift (X j) (word j) q).trans ?_
    exact mul_le_mul (pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) (O j)) (XH j)
      (tsum_nonneg (torusGradeTerm_nonneg _ _)) (by positivity [Real.pi_pos])
  refine ⟨fun j=>(R j).1,?_⟩
  simp only [channelGrade,Nat.zero_add]
  calc
    _ ≤ ∑ j,(torusGrade q (background j)+(2*Real.pi)^order*srGrade b l x) :=
      Finset.sum_le_sum fun j _=>(R j).2 q |>.trans (add_le_add (le_refl _) (DH j))
    _ = _ := by rw [Finset.sum_add_distrib]; simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; dsimp [C]; ring

theorem original_affine_physical_jet_coefficient_tame (background : TorusChannels ι J)
    (BG : channelsRapid background) (word : J→List ι) (pick : J→I)
    (order : ℕ) (O : ∀ j,(word j).length≤order)
    (K U : Set (J→ℝ)) (KC : IsCompact K) (UO : IsOpen U) (KU : K⊆U)
    (G : (J→ℝ)→ℂ) (HG : ContDiffOn ℝ ∞ G U)
    (b bOut loss : ℕ) (h₁ : 1+order≤b)
    (h₂ : bOut+2*(d+1)+1+order≤b+loss) (r : ℝ) (r₀ : 0≤r)
    (rangeK : ∀ x : RapidChannels ι I,srGrade b 0 x<r →
      ∀ z,realJetReadout (affinePhysicalJet background word pick x) z∈K) :
    ∃ G' : (J→ℝ)→ℂ, ∃ S : ContDiff ℝ ∞ G',
      ∃ M : ℕ→ℝ, (∀ k,0≤M k) ∧
      ∀ x : RapidChannels ι I,srGrade b 0 x<r → ∀ k,
      let u := affinePhysicalJet background word pick x
      let a := smoothPeriodicSuperposition G' S.continuous u
      TorusRapid a ∧
      torusLift a = G ∘ realJetReadout u ∧
      torusGrade (bOut+k) a≤M k*(1+srGrade b (k+loss) x) := by
  obtain ⟨V,_,KV,_,G',S,Eq⟩ := original_compact_jet_smooth_extension K U KC UO KU G HG
  choose A A₀ ABound using (fun k : ℕ=>
    original_compact_jet_outer_uniform G' S K KC (bOut+k+2*(d+1)))
  let C := (Fintype.card J:ℝ)*(2*Real.pi)^order
  let L := 1+channelGrade 0 1 background+C*r
  have C₀ : 0≤C := by dsimp [C]; positivity [Real.pi_pos]
  have L₀ : 0≤L := by
    dsimp [L]
    have := original_channel_grade_nonneg 0 1 background
    positivity
  let m (k : ℕ) := bOut+k+2*(d+1)
  let V (k : ℕ) := (Fintype.card (OrderedFinpartition (m k)):ℝ)*A k*
    (2*L)^(m k)*(2*Real.pi)^(m k+m k)
  let D (k : ℕ) := 1+channelGrade 0 (m k+1) background+C
  let M (k : ℕ) := (classicalToFourierConstant d (bOut+k)*(A k+V k))*D k
  have V₀ (k : ℕ) : 0≤V k := by dsimp [V]; positivity [A₀ k,Real.pi_pos]
  have D₀ (k : ℕ) : 0≤D k := by
    dsimp [D]
    have := original_channel_grade_nonneg 0 (m k+1) background
    positivity
  have MM (k : ℕ) : 0≤classicalToFourierConstant d (bOut+k)*(A k+V k) :=
    mul_nonneg (classical_to_fourier_constant_nonnegative _ _) (add_nonneg (A₀ k) (V₀ k))
  refine ⟨G',S,M,fun k=>mul_nonneg (MM k) (D₀ k),?_⟩
  intro x xb k u a
  have low := original_affine_physical_jet_grade background BG word pick x order O
    1 b 0 (by omega)
  have high := original_affine_physical_jet_grade background BG word pick x order O
    (m k+1) b (k+loss) (by dsimp [m]; omega)
  have U' : channelsRapid u := low.1
  have L' : jetBudget u 1≤L := by
    exact (add_le_add (le_refl 1) low.2).trans (by
      dsimp [L]
      linarith [mul_le_mul_of_nonneg_left xb.le C₀])
  have R := sr_grade_nonneg b (k+loss) x
  have H' : jetBudget u (m k+1)≤D k*(1+srGrade b (k+loss) x) := by
    refine (add_le_add (le_refl 1) high.2).trans ?_
    have R₀ := original_channel_grade_nonneg 0 (m k+1) background
    dsimp only [D,C]
    nlinarith [mul_nonneg R₀ R]
  have U₀ : 0≤jetBudget u 1 := zero_le_one.trans (jet_budget_one_le _ _)
  have V' : (Fintype.card (OrderedFinpartition (m k)):ℝ)*A k*
      (2*jetBudget u 1)^(m k)*(2*Real.pi)^(m k+m k)≤V k := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity [A₀ k]))
      (by positivity [Real.pi_pos])
  have Sm : ContDiff ℝ ∞ (torusLift a) :=
    S.comp (original_real_jet_readout_smooth u U')
  refine ⟨actual_classical_torus_has_all_spectral_grades a Sm,?_,?_⟩
  · funext z
    exact Eq (KV (rangeK x xb z))
  have F := original_actual_superposition_high_fourier u U' G' S (bOut+k) (A k)
    (A₀ k) (fun j hj z=>ABound k j hj _ (rangeK x xb z))
  refine F.trans ?_
  have L₁ := mul_le_mul_of_nonneg_left (add_le_add (le_refl (A k)) V')
    (classical_to_fourier_constant_nonnegative d (bOut+k))
  exact (mul_le_mul L₁ H' (zero_le_one.trans (jet_budget_one_le _ _)) (MM k)).trans_eq
    (by dsimp only [M]; ring)

#print axioms original_affine_physical_jet_grade
#print axioms original_affine_physical_jet_coefficient_tame
end SAQG.Sections.Gravity.MaterialNash
