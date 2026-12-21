import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-! A single ambient Schur/log function for all four-dimensional
hinge wedges. Its inputs are the Gram entries on two tangent vectors
and two actual rays. Quantitative bounds and strict margins specify
a compact set without assuming any bound on angle derivatives. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 900000

/-- Standalone real formula, definitionally the same as the recovered
geometric Schur/angle formula. Keeping it independent of physical
registers makes the analytic layer checkable without their imports. -/
def wedgeScalarSchur (A B C U V X Y Q : ℝ) : ℝ :=
  Q-(C*U*X-B*(U*Y+V*X)+A*V*Y)/(A*C-B^2)

abbrev WedgePacket := ℝ × ℝ × ℝ

def wedgeGramDiscriminant (r s q : ℝ) : ℝ := q^2-r*s

def wedgePacketArea (pos : Bool) (z : WedgePacket) : ℝ :=
  if pos then Real.sqrt (wedgeGramDiscriminant z.1 z.2.1 z.2.2)
  else -Real.sqrt (wedgeGramDiscriminant z.1 z.2.1 z.2.2)

def wedgePacketAngle (pos : Bool) (z : WedgePacket) : ℝ :=
  (1/2:ℝ)*Real.log ((z.2.2+wedgePacketArea pos z)/(z.2.2-wedgePacketArea pos z))

def wedgePacketStrict : Set WedgePacket :=
  {z | 0<wedgeGramDiscriminant z.1 z.2.1 z.2.2 ∧ 0<z.1 ∧ 0<z.2.1}

theorem isOpen_wedgePacketStrict : IsOpen wedgePacketStrict := by
  have hD : Continuous (fun z : WedgePacket => wedgeGramDiscriminant z.1 z.2.1 z.2.2) := by
    unfold wedgeGramDiscriminant
    exact (continuous_snd.snd.pow 2).sub (continuous_fst.mul continuous_snd.fst)
  have hc : Continuous (fun _ : WedgePacket => (0:ℝ)) := continuous_const
  exact (isOpen_lt hc hD).inter ((isOpen_lt hc continuous_fst).inter (isOpen_lt hc continuous_snd.fst))

theorem wedgePacketAngle_contDiffAt (pos : Bool) (z : WedgePacket) (n : ℕ∞ω)
    (hz : z∈wedgePacketStrict) : ContDiffAt ℝ n (wedgePacketAngle pos) z := by
  let V := wedgePacketArea pos
  have hD : ContDiffAt ℝ n (fun x : WedgePacket => wedgeGramDiscriminant x.1 x.2.1 x.2.2) z := by
    unfold wedgeGramDiscriminant
    exact (contDiff_snd.snd.contDiffAt.pow 2).sub
      (contDiff_fst.contDiffAt.mul contDiff_snd.fst.contDiffAt)
  have hV : ContDiffAt ℝ n V z := by
    cases pos
    · exact (hD.sqrt hz.1.ne').neg
    · exact hD.sqrt hz.1.ne'
  have hs : (V z)^2=wedgeGramDiscriminant z.1 z.2.1 z.2.2 := by
    cases pos <;> simp [V,wedgePacketArea,Real.sq_sqrt hz.1.le]
  have hprod : (z.2.2+V z)*(z.2.2-V z)=z.1*z.2.1 := by
    unfold wedgeGramDiscriminant at hs
    nlinarith only [hs]
  have hn : (z.2.2+V z)*(z.2.2-V z)≠0 := by
    rw [hprod]
    exact mul_ne_zero hz.2.1.ne' hz.2.2.ne'
  have hnn := mul_ne_zero_iff.mp hn
  have hq : ContDiffAt ℝ n (fun z : WedgePacket => z.2.2) z := contDiff_snd.snd.contDiffAt
  have hnum := hq.add hV
  have hden := hq.sub hV
  have hd0 : (fun w : WedgePacket => w.2.2-V w) z≠0 := hnn.2
  exact contDiffAt_const.mul ((hnum.div hden hd0).log (div_ne_zero hnn.1 hnn.2))


abbrev WedgeGram := Fin 4 → Fin 4 → ℝ

def wedgeTangentDet (M : WedgeGram) : ℝ := M 0 0*M 1 1-(M 0 1)^2

def wedgeSchur (M : WedgeGram) (i j : Fin 4) : ℝ :=
  wedgeScalarSchur (M 0 0) (M 0 1) (M 1 1) (M 0 i) (M 1 i) (M 0 j) (M 1 j) (M i j)

def wedgeNormalPacket (M : WedgeGram) : WedgePacket :=
  (wedgeSchur M 2 2,wedgeSchur M 3 3,wedgeSchur M 2 3)

def wedgeStrict : Set WedgeGram :=
  {M | wedgeTangentDet M≠0 ∧ wedgeNormalPacket M∈wedgePacketStrict}

def wedgeUniversal (pos : Bool) (M : WedgeGram) : ℝ :=
  wedgePacketAngle pos (wedgeNormalPacket M)

theorem wedgeGram_apply_contDiff (n : ℕ∞ω) (i j : Fin 4) :
    ContDiff ℝ n (fun M : WedgeGram => M i j) :=
  (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) j).comp
    (contDiff_apply ℝ (fun _ : Fin 4 => Fin 4→ℝ) i)

theorem wedgeTangentDet_contDiff (n : ℕ∞ω) : ContDiff ℝ n wedgeTangentDet :=
  ((wedgeGram_apply_contDiff n 0 0).mul (wedgeGram_apply_contDiff n 1 1)).sub
    ((wedgeGram_apply_contDiff n 0 1).pow 2)

theorem wedgeSchur_contDiffAt (M : WedgeGram) (n : ℕ∞ω) (i j : Fin 4)
    (h : wedgeTangentDet M≠0) : ContDiffAt ℝ n (fun x : WedgeGram => wedgeSchur x i j) M := by
  let H (i j : Fin 4) := (wedgeGram_apply_contDiff n i j).contDiffAt (x:=M)
  unfold wedgeSchur wedgeScalarSchur
  exact (H i j).sub (((((H 1 1).mul (H 0 i)).mul (H 0 j)).sub
    ((H 0 1).mul (((H 0 i).mul (H 1 j)).add ((H 1 i).mul (H 0 j))))).add
    (((H 0 0).mul (H 1 i)).mul (H 1 j)) |>.div (wedgeTangentDet_contDiff n).contDiffAt h)

theorem wedgeNormalPacket_contDiffAt (M : WedgeGram) (n : ℕ∞ω)
    (h : wedgeTangentDet M≠0) : ContDiffAt ℝ n wedgeNormalPacket M :=
  (wedgeSchur_contDiffAt M n 2 2 h).prodMk
    ((wedgeSchur_contDiffAt M n 3 3 h).prodMk (wedgeSchur_contDiffAt M n 2 3 h))

theorem isOpen_wedgeStrict : IsOpen wedgeStrict := by
  apply isOpen_iff_mem_nhds.mpr
  intro M h
  change {x : WedgeGram | wedgeTangentDet x≠0} ∩ (wedgeNormalPacket ⁻¹' wedgePacketStrict)∈𝓝 M
  refine inter_mem ?_ ?_
  · exact (wedgeTangentDet_contDiff 1).continuous.continuousAt
      (isOpen_ne.mem_nhds h.1)
  · exact (wedgeNormalPacket_contDiffAt M 1 h.1).continuousAt
      (isOpen_wedgePacketStrict.mem_nhds h.2)

theorem wedgeUniversal_contDiffOn (pos : Bool) (n : ℕ∞ω) :
    ContDiffOn ℝ n (wedgeUniversal pos) wedgeStrict := by
  intro M h
  exact ((wedgePacketAngle_contDiffAt pos _ n h.2).comp M
    (wedgeNormalPacket_contDiffAt M n h.1)).contDiffWithinAt

/-- Bounded Gram coordinates and four strict lower margins are data
about a normalized geometric class, not derivative or limit premises. -/
def compactWedgeClass (C μ : ℝ) : Set WedgeGram :=
  Metric.closedBall 0 C ∩
    {M | μ≤|wedgeTangentDet M| ∧
         μ≤(wedgeNormalPacket M).1 ∧ μ≤(wedgeNormalPacket M).2.1 ∧
         μ≤wedgeGramDiscriminant (wedgeNormalPacket M).1
           (wedgeNormalPacket M).2.1 (wedgeNormalPacket M).2.2}

theorem compactWedgeClass_isCompact (C μ : ℝ) (hμ : 0<μ) :
    IsCompact (compactWedgeClass C μ) := by
  let S : Set WedgeGram := {M | μ≤|wedgeTangentDet M|}
  have hS : IsClosed S := isClosed_le continuous_const (wedgeTangentDet_contDiff 1).continuous.abs
  have hg : ContinuousOn wedgeNormalPacket S := by
    intro M hM
    have hd : wedgeTangentDet M≠0 := by
      intro hz
      have hm : μ≤|wedgeTangentDet M| := hM
      rw [hz,abs_zero] at hm
      exact (not_le_of_gt hμ) hm
    exact (wedgeNormalPacket_contDiffAt M 1 hd).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fun M => wedgeGramDiscriminant (wedgeNormalPacket M).1
      (wedgeNormalPacket M).2.1 (wedgeNormalPacket M).2.2) S := by
    unfold wedgeGramDiscriminant
    exact ((hg.snd.snd).pow 2).sub (hg.fst.mul hg.snd.fst)
  have hc : ContinuousOn (fun _ : WedgeGram => μ) S := continuousOn_const
  have h₁ := hS.isClosed_le hc hg.fst
  have h₂ := hS.isClosed_le hc hg.snd.fst
  have h₃ := hS.isClosed_le hc hD
  apply (isCompact_closedBall (0:WedgeGram) C).of_isClosed_subset
    (t := compactWedgeClass C μ) ?_ inter_subset_left
  have he : compactWedgeClass C μ=
      Metric.closedBall 0 C ∩
        ({M∈S | μ≤(wedgeNormalPacket M).1} ∩
         {M∈S | μ≤(wedgeNormalPacket M).2.1} ∩
         {M∈S | μ≤wedgeGramDiscriminant (wedgeNormalPacket M).1
           (wedgeNormalPacket M).2.1 (wedgeNormalPacket M).2.2}) := by
    ext M
    simp only [compactWedgeClass,mem_inter_iff,mem_ofPred_eq,S]
    tauto
  rw [he]
  exact isClosed_closedBall.inter ((h₁.inter h₂).inter h₃)

theorem compactWedgeClass_isStrict (C μ : ℝ) (hμ : 0<μ) :
    compactWedgeClass C μ⊆wedgeStrict := by
  intro M h
  refine ⟨?_,hμ.trans_le h.2.2.2.2,hμ.trans_le h.2.2.1,hμ.trans_le h.2.2.2.1⟩
  intro hz
  have hm : μ≤|wedgeTangentDet M| := h.2.1
  rw [hz,abs_zero] at hm
  exact (not_le_of_gt hμ) hm

theorem compactWedgeClass_uniform_ambient (C μ : ℝ) (hμ : 0<μ) (pos : Bool) :
    ∃ δ : ℝ, 0<δ ∧ cthickening δ (compactWedgeClass C μ)⊆wedgeStrict ∧
      ∀ j : ℕ, ∃ B : ℝ, 0≤B ∧ ∀ x∈cthickening δ (compactWedgeClass C μ),
        ‖iteratedFDeriv ℝ j (wedgeUniversal pos) x‖≤B :=
  by
    have hK := compactWedgeClass_isCompact C μ hμ
    obtain ⟨δ,hδ,hS⟩ := hK.exists_cthickening_subset_open isOpen_wedgeStrict (compactWedgeClass_isStrict C μ hμ)
    refine ⟨δ,hδ,hS,?_⟩
    intro j
    have hc : ContinuousOn (iteratedFDeriv ℝ j (wedgeUniversal pos)) (cthickening δ (compactWedgeClass C μ)) := by
      intro x hx
      have hs := (wedgeUniversal_contDiffOn pos ∞).contDiffAt (isOpen_wedgeStrict.mem_nhds (hS hx))
      exact (hs.continuousAt_iteratedFDeriv (k:=j) (by simp)).continuousWithinAt
    obtain ⟨B,hB⟩ := hK.cthickening.bddAbove_image hc.norm
    exact ⟨max B 0,le_max_right _ _,fun x hx => (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

/-- Linear precomposition controls the actual intrinsic length jets on
each wedge, even with a different physical geometry on every mesh. -/
theorem wedgeUniversal_iteratedFDeriv_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V→L[ℝ] WedgeGram) (pos : Bool) (x : V) (j : ℕ) (hx : L x∈wedgeStrict) (B A : ℝ)
    (hB : ‖iteratedFDeriv ℝ j (wedgeUniversal pos) (L x)‖≤B) (hA : ‖L‖≤A) :
    ‖iteratedFDeriv ℝ j (wedgeUniversal pos ∘ L) x‖≤B*A^j := by
  let U := wedgeStrict
  have ho : IsOpen U := isOpen_wedgeStrict
  have hu : x∈L ⁻¹' U := hx
  have hf := L.iteratedFDerivWithin_comp_right (wedgeUniversal_contDiffOn pos (j:ℕ∞ω))
    ho.uniqueDiffOn (ho.preimage L.continuous).uniqueDiffOn hx le_rfl
  rw [iteratedFDerivWithin_of_isOpen j (ho.preimage L.continuous) hu,
    iteratedFDerivWithin_of_isOpen j ho hx] at hf
  rw [hf]
  have h := (iteratedFDeriv ℝ j (wedgeUniversal pos) (L x)).norm_compContinuousLinearMap_le
    (fun _ : Fin j => L)
  refine h.trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul hB (pow_le_pow_left₀ (norm_nonneg L) hA _) (by positivity)
    ((norm_nonneg _).trans hB)

#print axioms compactWedgeClass_isCompact
#print axioms compactWedgeClass_uniform_ambient
#print axioms wedgeUniversal_iteratedFDeriv_bound
end
end SAQG.Sections.Gravity.ReggeInterpolation
