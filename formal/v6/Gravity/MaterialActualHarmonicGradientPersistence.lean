import Gravity.MaterialActualMixedRankPersistence

/-! A common compact circle for the two finite transverse gradients.
The inverse gradients are two independent parameters, not unrelated
small pointwise perturbations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Metric Set
open scoped Topology Matrix
namespace SAQG.Sections.Gravity.MaterialGramConnection

def actualHarmonicGradientTemplate
    (L X Z : Matrix (Fin 3) (Fin 3) ℝ) (a b : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := L+a • X+b • Z

@[simp] theorem actualHarmonicGradientTemplate_zero
    (L X Z : Matrix (Fin 3) (Fin 3) ℝ) :
    actualHarmonicGradientTemplate L X Z 0 0=L := by
  simp [actualHarmonicGradientTemplate]

/-- A single pair of finite positive gradients can be chosen for the
entire circle, and in fact both gradients can vary independently beyond
a common threshold. No separate error rate in α or β is an input. -/
theorem original_actual_harmonic_gradient_compact_persistence
    (L X Z : ℝ→Matrix (Fin 3) (Fin 3) ℝ)
    (hL : ContinuousOn L (Icc (0:ℝ) (2*Real.pi)))
    (hX : ContinuousOn X (Icc (0:ℝ) (2*Real.pi)))
    (hZ : ContinuousOn Z (Icc (0:ℝ) (2*Real.pi)))
    (hRank : ∀ y∈Icc (0:ℝ) (2*Real.pi),(L y).det≠0) :
    ∃ B>0, ∀ α β : ℝ, B<α → B<β →
      ∀ y∈Icc (0:ℝ) (2*Real.pi),
      (actualHarmonicGradientTemplate (L y) (X y) (Z y) α⁻¹ β⁻¹).det ≠ 0 := by
  let K := Icc (0:ℝ) (2*Real.pi)
  have p0 : (0:ℝ)≤2*Real.pi := by positivity
  let clip := fun y : ℝ=>(projIcc 0 (2*Real.pi) p0 y : ℝ)
  have cC : Continuous clip := continuous_subtypeVal.comp (continuous_projIcc (h:=p0))
  have cK (y : ℝ) : clip y∈K := (projIcc 0 (2*Real.pi) p0 y).property
  have ec (y : ℝ) (hy : y∈K) : clip y=y := by
    unfold clip
    rw [projIcc_of_mem p0 hy]
  let F := fun p : (ℝ×ℝ)×ℝ=>
    (actualHarmonicGradientTemplate (L (clip p.2)) (X (clip p.2)) (Z (clip p.2))
      p.1.1 p.1.2).det
  have lC : Continuous (L ∘ clip) := hL.comp_continuous cC cK
  have xC : Continuous (X ∘ clip) := hX.comp_continuous cC cK
  have zC : Continuous (Z ∘ clip) := hZ.comp_continuous cC cK
  have FC : Continuous F := by
    exact (((lC.comp continuous_snd).add
      ((continuous_fst.comp continuous_fst).smul (xC.comp continuous_snd))).add
      ((continuous_snd.comp continuous_fst).smul (zC.comp continuous_snd))).matrix_det
  let S := (((Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) ×ˢ K) ∩ F ⁻¹' ({0}:Set ℝ))
  have SC : IsCompact S := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).inter_right
    (isClosed_singleton.preimage FC)
  have BC : IsClosed (Prod.fst '' S) := (SC.image continuous_fst).isClosed
  have z0 : (0 : ℝ×ℝ)∉Prod.fst '' S := by
    rintro ⟨⟨⟨a,b⟩,y⟩,⟨⟨_,hy⟩,e⟩,ab⟩
    change (a,b)=(0,0) at ab
    rcases Prod.mk.inj ab with ⟨rfl,rfl⟩
    apply hRank y hy
    simpa [F,ec y hy] using e
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp BC.isOpen_compl (0 : ℝ×ℝ) z0
  let R := min r 1
  have hR : 0<R := lt_min hr zero_lt_one
  refine ⟨R⁻¹,inv_pos.2 hR,?_⟩
  intro α β ha hb' y hy ne0
  have ap : 0<α := (inv_pos.2 hR).trans ha
  have bp : 0<β := (inv_pos.2 hR).trans hb'
  have ar : α⁻¹<R := by
    have a := (inv_lt_inv₀ ap (inv_pos.2 hR)).mpr ha
    simpa only [inv_inv] using a
  have br : β⁻¹<R := by
    have b := (inv_lt_inv₀ bp (inv_pos.2 hR)).mpr hb'
    simpa only [inv_inv] using b
  have ra : α⁻¹<r := ar.trans_le (min_le_left _ _)
  have rb : β⁻¹<r := br.trans_le (min_le_left _ _)
  have ao : α⁻¹≤1 := ar.le.trans (min_le_right _ _)
  have bo : β⁻¹≤1 := br.le.trans (min_le_right _ _)
  have ballmem : (α⁻¹,β⁻¹) ∈ ball (0:ℝ×ℝ) r := by
    change dist (α⁻¹,β⁻¹) ((0:ℝ),(0:ℝ))<r
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_pos (inv_pos.2 ap),
      abs_of_pos (inv_pos.2 bp)]
    exact max_lt_iff.mpr ⟨ra,rb⟩
  have nBad := (show ball (0:ℝ×ℝ) r⊆(Prod.fst '' S)ᶜ from hb) ballmem
  apply nBad
  refine ⟨((α⁻¹,β⁻¹),y),⟨⟨⟨⟨?_,ao⟩,⟨?_,bo⟩⟩,hy⟩,?_⟩,rfl⟩
  · linarith [inv_pos.2 ap]
  · linarith [inv_pos.2 bp]
  · simpa [F,ec y hy] using ne0

#print axioms original_actual_harmonic_gradient_compact_persistence
end SAQG.Sections.Gravity.MaterialGramConnection
