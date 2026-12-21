import Uniform9Outer
/-! One gradient pair followed by a common punctured amplitude interval.
All angles use the same physical parameters. The proof applies to any
open test on the angle and the actual normalized four-by-four array. -/
open Matrix Filter Set Asymptotics
open scoped BigOperators Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section
set_option maxHeartbeats 380000
set_option maxRecDepth 2800
set_option autoImplicit false
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

open S09 (Launch Preparation)
attribute [local irreducible] movingLaboratory movingU movingInv
variable {p : ChartParameters}
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]


variable {ζ : ℝ}

theorem ordered_ring_open (f : ℝ → Frame p) (ζ : ℝ) {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ y, SourceRange (rankRef p y)) (hη : 0 < p.η)
    (hD : ∀ y ∈ K, sourceLeadingHarmonicMinor 2 (f y).c₁ (f y).c₂ y ≠ 0)
    (a : Gradient → Family p 2 ζ H)
    (phys : ∀ᶠ g in atTop, RingTrial f g (a g))
    (U : Set (ℝ × Mat4)) (op : IsOpen U) (inside : ∀ y ∈ K, (y,ringLimit f ζ y) ∈ U) :
    ∀ᶠ g in (atTop : Filter Gradient), ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ y ∈ K,
      ((a g y).block e).det ≠ 0 ∧ (y,(a g y).computed e) ∈ U := by
  have pos : ∀ᶠ g in (atTop : Filter Gradient), (1,1) ≤ g := eventually_ge_atTop _
  have ht := (phys.and pos).mono (fun g h => ringT_cont f g (a g) h.1 h.2)
  obtain ⟨g₀,trial,large⟩ := (phys.and pos).exists
  have hq := quiet_cont (a g₀) h (fun y => (trial_ready f g₀ (a g₀) trial large y).1) trial.1
  filter_upwards [outer_uniform f ζ hK h hη hD hq ht U op inside,phys,pos] with g gout r hg
  apply uniform_of_local hK
  intro y hy
  have c := trial_ready f g (a g) r hg
  have rate : (a g y).b.mixedJet (a g y).E =
      Template 2 y (f y).c₁ (f y).c₂ ((f y).aux y) ((f y).mat y 0) ((f y).mat y 1) g *
        actualSourceGradientMatrix g.1 g.2 := by
    simpa only [Template,ringT,ringL,Nat.cast_ofNat] using (c y).2
  have det : (Template 2 y (f y).c₁ (f y).c₂ ((f y).aux y)
      ((f y).mat y 0) ((f y).mat y 1) g).det ≠ 0 := by
    simpa only [Template,ringT,ringL,Nat.cast_ofNat] using (gout y hy).1
  obtain ⟨rank,t⟩ := joint_fixed (a g) (h y) (fun z => (c z).1) r.1 g
    (f y).c₁ (f y).c₂ ((f y).aux y) ((f y).mat y 0) ((f y).mat y 1)
    (ne_of_gt (zero_lt_one.trans_le hg.1)) (ne_of_gt (zero_lt_one.trans_le hg.2)) det rate
  exact rank.and ((tendsto_snd.prodMk_nhds t).eventually (op.mem_nhds (gout y hy).2))

def ringInterval : Set ℝ := Icc 0 (2*Real.pi)

theorem ordered_ring_positive (f : ℝ → Frame p) (ζ : ℝ)
    (h : ∀ y, SourceRange (rankRef p y)) (hη : 0 < p.η) (hnz : ζ ≠ 0)
    (h₁ : ∀ y ∈ ringInterval, |(f y).c₁| ≤ 32/15)
    (h₂ : ∀ y ∈ ringInterval, |(f y).c₂| ≤ Real.sqrt 3/4)
    (a : Gradient → Family p 2 ζ H)
    (phys : ∀ᶠ g in atTop, RingTrial f g (a g)) :
    ∀ᶠ g in (atTop : Filter Gradient), ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ y ∈ ringInterval,
      ((a g y).block e).det ≠ 0 ∧ 0 < ((a g y).computed e).det := by
  have hd (y : ℝ) (hy : y ∈ ringInterval) :=
    (D_positive (f y).c₁ (f y).c₂ y (h₁ y hy) (h₂ y hy)).ne'
  have op : IsOpen {w : ℝ × Mat4 | 0 < w.2.det} := isOpen_lt continuous_const continuous_snd.matrix_det
  have inside : ∀ y ∈ ringInterval, (y,ringLimit f ζ y) ∈ {w : ℝ × Mat4 | 0 < w.2.det} := by
    intro y hy
    change 0 < (ringLimit f ζ y).det
    rw [ringLimit,limitMatrix,det_expected]
    have hr := r_pos p (h y).apos (h y).bpos hη (h y).mix
    have dn : sourceLeadingHarmonicMinor ((2:ℕ):ℝ) (f y).c₁ (f y).c₂ y ≠ 0 := by
      simpa only [Nat.cast_ofNat] using hd y hy
    exact mul_pos (sq_pos_of_pos hr) (sq_pos_of_ne_zero (div_ne_zero hnz dn))
  have final := ordered_ring_open f ζ (K:=ringInterval) isCompact_Icc h hη hd a phys _ op inside
  simpa only [Set.mem_ofPred_eq] using final

theorem common_ring_choice (f : ℝ → Frame p) (ζ : ℝ)
    (h : ∀ y, SourceRange (rankRef p y)) (hη : 0 < p.η) (hnz : ζ ≠ 0)
    (h₁ : ∀ y ∈ ringInterval, |(f y).c₁| ≤ 32/15)
    (h₂ : ∀ y ∈ ringInterval, |(f y).c₂| ≤ Real.sqrt 3/4)
    (a : Gradient → Family p 2 ζ H)
    (phys : ∀ᶠ g in atTop, RingTrial f g (a g)) (G δ : ℝ) (hδ : 0 < δ) :
    ∃ g : Gradient, G < g.1 ∧ G < g.2 ∧ ∃ e : ℝ, 0 < |e| ∧ |e| < δ ∧
      ∀ y ∈ ringInterval, ((a g y).block e).det ≠ 0 ∧ 0 < ((a g y).computed e).det := by
  obtain ⟨g,c,b⟩ := ((ordered_ring_positive f ζ h hη hnz h₁ h₂ a phys).and
    (eventually_ge_atTop (G+1,G+1))).exists
  refine ⟨g,lt_of_lt_of_le (by linarith : G < G+1) b.1,
    lt_of_lt_of_le (by linarith : G < G+1) b.2,?_⟩
  have small : ∀ᶠ e in 𝓝[≠] (0:ℝ), |e| < δ :=
    (continuous_abs.continuousWithinAt.tendsto).eventually (gt_mem_nhds (by simpa using hδ))
  obtain ⟨e,hc,hs,ne⟩ := (c.and (small.and self_mem_nhdsWithin)).exists
  exact ⟨e,abs_pos.mpr (show e ≠ 0 from ne),hs,hc⟩

#print axioms ordered_ring_open
#print axioms ordered_ring_positive
#print axioms common_ring_choice

end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9

