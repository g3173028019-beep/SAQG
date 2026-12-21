import Gravity.ReggeNormalGramJet
import Gravity.NonlinearLengthRay

/-! Smoothness and uniform derivative bounds for the actual strict
signed log-angle branch on compact normalized Gram or length tubes.
The branch is not extended through null geometry. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Metric
open scoped Topology ContDiff
noncomputable section

def strictGramPackets : Set GramPacket :=
  {z | 0<SignedGramAngle.gramDiscriminant z.1 z.2.1 z.2.2 ∧ 0<z.1 ∧ 0<z.2.1}

theorem isOpen_strictGramPackets : IsOpen strictGramPackets := by
  have hD : Continuous (fun z : GramPacket => SignedGramAngle.gramDiscriminant z.1 z.2.1 z.2.2) := by
    unfold SignedGramAngle.gramDiscriminant
    fun_prop
  have hc : Continuous (fun _ : GramPacket => (0:ℝ)) := continuous_const
  exact (isOpen_lt hc hD).inter
    ((isOpen_lt hc continuous_fst).inter
      (isOpen_lt hc (continuous_fst.comp continuous_snd)))

theorem signedAngleMap_smoothAt (pos : Bool) (z : GramPacket) (n : ℕ∞ω)
    (hz : z∈strictGramPackets) : ContDiffAt ℝ n (signedAngleMap pos) z := by
  let V : GramPacket→ℝ := fun x => SignedGramAngle.signedArea pos x.1 x.2.1 x.2.2
  have hD : ContDiffAt ℝ n (fun x : GramPacket => SignedGramAngle.gramDiscriminant x.1 x.2.1 x.2.2) z := by
    unfold SignedGramAngle.gramDiscriminant
    fun_prop
  have hV : ContDiffAt ℝ n V z := by
    cases pos
    · exact (hD.sqrt hz.1.ne').neg
    · exact hD.sqrt hz.1.ne'
  have hs : (V z)^2=SignedGramAngle.gramDiscriminant z.1 z.2.1 z.2.2 := by
    cases pos <;> simp [V,SignedGramAngle.signedArea,Real.sq_sqrt hz.1.le]
  have hprod : (z.2.2+V z)*(z.2.2-V z)=z.1*z.2.1 := by
    unfold SignedGramAngle.gramDiscriminant at hs
    nlinarith only [hs]
  have hn : (z.2.2+V z)*(z.2.2-V z)≠0 := by
    rw [hprod]
    exact mul_ne_zero hz.2.1.ne' hz.2.2.ne'
  have hnn := mul_ne_zero_iff.mp hn
  have hq : ContDiffAt ℝ n (fun z : GramPacket => z.2.2) z := by fun_prop
  have hnum : ContDiffAt ℝ n (fun w : GramPacket => w.2.2+V w) z := hq.add hV
  have hden : ContDiffAt ℝ n (fun w : GramPacket => w.2.2-V w) z := hq.sub hV
  have hden0 : (fun w : GramPacket => w.2.2-V w) z≠0 := hnn.2
  have hfrac : ContDiffAt ℝ n (fun w : GramPacket => (w.2.2+V w)/(w.2.2-V w)) z :=
    ContDiffAt.div (x:=z) hnum hden hden0
  exact contDiffAt_const.mul (hfrac.log (div_ne_zero hnn.1 hnn.2))

theorem strict_Gram_compact_angle_tube (pos : Bool) (K : Set GramPacket)
    (hK : IsCompact K) (hStrict : K⊆strictGramPackets) :
    ∃ δ : ℝ, 0<δ ∧ cthickening δ K⊆strictGramPackets ∧
      ∀ j : ℕ, ∃ B : ℝ, 0≤B ∧ ∀ x∈cthickening δ K,
        ‖iteratedFDeriv ℝ j (signedAngleMap pos) x‖≤B := by
  apply compact_open_defect_derivatives _ K _ hK isOpen_strictGramPackets hStrict
  intro x hx
  exact (signedAngleMap_smoothAt pos x _ hx).contDiffWithinAt

theorem strict_local_length_angle_smooth
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set V) (G : V→GramPacket) (pos : Bool)
    (hG : ContDiffOn ℝ ∞ G U) (strict : MapsTo G U strictGramPackets) :
    ContDiffOn ℝ ∞ (signedAngleMap pos ∘ G) U := by
  intro x hx
  exact (signedAngleMap_smoothAt pos (G x) _ (strict hx)).comp_contDiffWithinAt x (hG x hx)

end
end SAQG.Sections.Gravity.ReggeInterpolation
