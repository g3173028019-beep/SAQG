import Gravity.IntrinsicKuhnLocalJets

/-! Every angle edge and every area side can be read directly from one
indexed metric/Christoffel boundary problem, by reindexing its controls. -/
namespace SAQG.Sections.Gravity.GeodesicRescaled
noncomputable section

variable {P Q E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def UniformChart.reindex (U : UniformChart P E) (f : Q → P) : UniformChart Q E where
  scale := U.scale ∘ f
  origin := U.origin ∘ f
  direction := U.direction ∘ f
  Γ := fun z => U.Γ (f z.1,z.2)
  g := fun z => U.g (f z.1,z.2)
  Γ_cont := fun q => U.Γ_cont (f q)
  A := U.A
  R := U.R
  b := U.b
  K := U.K
  L := U.L
  A_nonneg := U.A_nonneg
  R_nonneg := U.R_nonneg
  b_nonneg := U.b_nonneg
  K_nonneg := U.K_nonneg
  L_nonneg := U.L_nonneg
  direction_bound := fun q => U.direction_bound (f q)
  scale_bound := fun q => U.scale_bound (f q)
  coefficient_bound := fun q => U.coefficient_bound (f q)
  coefficient_lip := fun q => U.coefficient_lip (f q)
  strictly_into_ball := U.strictly_into_ball
  contract := U.contract

theorem UniformChart.reindexed_normalizedEnergy (U : UniformChart P E) (f : Q → P) (q : Q) :
    (U.reindex f).normalizedEnergy q=U.normalizedEnergy (f q) :=
  rfl

end
end SAQG.Sections.Gravity.GeodesicRescaled

namespace SAQG.Sections.Gravity.IntrinsicKuhnAngle
open AffineStar FlatDevelopedJet GeodesicRescaled RegisteredHingeArea
open scoped ContDiff
noncomputable section

abbrev JointChart := UniformChart (ShapeControl × StarEdge) Coord

def hingeSideEdge (i : Fin 3) : StarEdge :=
  (cycleCell 0, (![0,0,2] : Fin 3 → Fin 5) i, (![2,4,4] : Fin 3 → Fin 5) i)

def jointAngleChart (W : JointChart) : VariationSlices :=
  fun t => W.reindex (fun z => ((z.1,t),z.2))

def jointAreaChart (W : JointChart) (i : Fin 3) : UniformChart ShapeControl Coord :=
  W.reindex (fun p => (p,hingeSideEdge i))

theorem joint_chart_energy (W : JointChart) (p : ShapeControl) (e : StarEdge) :
    exactLengthFamily (jointAngleChart W) p e = W.normalizedEnergy (p,e) := by
  cases p
  rfl

/-- Construction from one metric-geodesic chart. The angle and area
registration is derived definitionally as two restrictions of the very same
actual BVP, rather than assumed between independently selected charts. -/
def KuhnJetTemplate.ofJointChart (W : JointChart) (B : ℝ → LinearStrain)
    (hFirst : matchedKuhnJets (jointAngleChart W) B)
    (hLength : ContDiff ℝ 5 (fun p : ShapeControl => fun e : StarEdge => W.normalizedEnergy (p,e)))
    (hGram : ∀ p, 0<gramDet (fun i => W.normalizedEnergy (p,hingeSideEdge i)))
    (w : ShapeControl → ℝ) (hW : ContDiff ℝ 3 w) :
    KuhnJetTemplate where
  chart := jointAngleChart W
  strain := B
  first := hFirst
  joint := by
    convert hLength using 1
    funext p e
    exact joint_chart_energy W p e
  side := jointAreaChart W
  sideMatch := by
    intro i p
    rw [joint_chart_energy]
    rfl
  sideSmooth := by
    intro i
    change ContDiff ℝ 3 (fun p : ShapeControl => W.normalizedEnergy (p,hingeSideEdge i))
    have hl := (contDiff_pi.1 hLength) (hingeSideEdge i)
    exact hl.of_le (by norm_num)
  sidePos := hGram
  test := w
  testSmooth := hW

end
end SAQG.Sections.Gravity.IntrinsicKuhnAngle
