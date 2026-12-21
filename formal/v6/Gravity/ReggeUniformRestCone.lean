import Gravity.ReggeUniformPhysicalWedge

/-! A common neighborhood for the frozen constant metric's actual
projected timelike/spacelike rest frame, uniform over varying Gram
frames with bounded entries and strictly nondegenerate hinge tangent.
The background rest marks are exact (−1,+1,0). No uniform affine
annihilation is postulated in this compactness proof. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1000000

def restConeStrict : Set WedgeGram :=
  {M | 0<wedgeTangentDet M ∧ wedgeSchur M 2 2<0 ∧
    0<wedgeSchur M 3 3-(wedgeSchur M 2 3)^2/wedgeSchur M 2 2}

theorem isOpen_restConeStrict : IsOpen restConeStrict := by
  apply isOpen_iff_mem_nhds.2
  intro M h
  have hd : 0<wedgeTangentDet M := h.1
  have hn : wedgeSchur M 2 2<0 := h.2.1
  have hT := (wedgeTangentDet_contDiff 1).continuous.continuousAt (x:=M)
  have h22 := (wedgeSchur_contDiffAt M 1 2 2 hd.ne').continuousAt
  have h23 := (wedgeSchur_contDiffAt M 1 2 3 hd.ne').continuousAt
  have h33 := (wedgeSchur_contDiffAt M 1 3 3 hd.ne').continuousAt
  have hR := h33.sub ((h23.pow 2).div h22 hn.ne)
  filter_upwards [hT (Ioi_mem_nhds hd),h22 (Iio_mem_nhds hn),hR (Ioi_mem_nhds h.2.2)]
    with x hT' h22' hR'
  exact ⟨hT',h22',hR'⟩

def compactRestReference (C μ : ℝ) : Set WedgeGram :=
  closedBall 0 C ∩ {M∈{N : WedgeGram | μ≤wedgeTangentDet N} |
    wedgeNormalPacket M=((-1:ℝ),1,0)}

theorem compactRestReference_isCompact (C μ : ℝ) (hμ : 0<μ) :
    IsCompact (compactRestReference C μ) := by
  let S : Set WedgeGram := {M | μ≤wedgeTangentDet M}
  have hS : IsClosed S := isClosed_le continuous_const (wedgeTangentDet_contDiff 1).continuous
  have hP : ContinuousOn wedgeNormalPacket S := by
    intro M hM
    exact (wedgeNormalPacket_contDiffAt M 1 (hμ.trans_le hM).ne').continuousAt.continuousWithinAt
  exact (isCompact_closedBall (0:WedgeGram) C).inter_right (hS.isClosed_eq hP continuousOn_const)

theorem compactRestReference_isStrict (C μ : ℝ) (hμ : 0<μ) :
    compactRestReference C μ⊆restConeStrict := by
  intro M h
  have hP : wedgeNormalPacket M=((-1:ℝ),1,0) := h.2.2
  have h22 : wedgeSchur M 2 2= -1 := congrArg Prod.fst hP
  have h33 : wedgeSchur M 3 3=1 := congrArg (fun v : WedgePacket => v.2.1) hP
  have h23 : wedgeSchur M 2 3=0 := congrArg (fun v : WedgePacket => v.2.2) hP
  refine ⟨hμ.trans_le h.2.1,?_⟩
  rw [h22,h33,h23]
  norm_num

def metricGramByPhysicalFrame (w : Fin 4→Coord) (g : EdgeMetric Coord) : WedgeGram :=
  fun i j => g (w i) (w j)

theorem metricGramByPhysicalFrame_dist_bound (w : Fin 4→Coord)
    (g h : EdgeMetric Coord) (B : ℝ) (hB : 0≤B) (hw : ∀ i,‖w i‖≤B) :
    dist (metricGramByPhysicalFrame w g) (metricGramByPhysicalFrame w h) ≤ B^2*‖g-h‖ := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  change ‖(g-h) (w i) (w j)‖≤_
  calc
    _≤‖(g-h) (w i)‖*‖w j‖ := ((g-h) (w i)).le_opNorm (w j)
    _≤(‖g-h‖*B)*B :=
      mul_le_mul (((g-h).le_opNorm (w i)).trans
        (mul_le_mul_of_nonneg_left (hw i) (ContinuousLinearMap.opNorm_nonneg (g-h))))
        (hw j) (norm_nonneg _) (mul_nonneg (ContinuousLinearMap.opNorm_nonneg (g-h)) hB)
    _=_ := by ring

theorem uniform_nearby_frozen_rest_cones (C μ B : ℝ) (hμ : 0<μ) (hB : 0≤B) :
    ∃ ε>0,∀ (w : Fin 4→Coord) (g : EdgeMetric Coord),
      (∀ i,‖w i‖≤B) →
      metricGramByPhysicalFrame w flatPairContinuous∈compactRestReference C μ →
      ‖g-flatPairContinuous‖≤ε →
      metricGramByPhysicalFrame w g∈restConeStrict := by
  obtain ⟨δ,hδ,hD⟩ := (compactRestReference_isCompact C μ hμ).exists_cthickening_subset_open
    isOpen_restConeStrict (compactRestReference_isStrict C μ hμ)
  let ε := δ/(1+B^2)
  refine ⟨ε,div_pos hδ (by positivity),?_⟩
  intro w g hw hFlat hClose
  apply hD
  apply mem_cthickening_of_dist_le _ (metricGramByPhysicalFrame w flatPairContinuous) _ _ hFlat
  refine (metricGramByPhysicalFrame_dist_bound w g flatPairContinuous B hB hw).trans ?_
  refine (mul_le_mul_of_nonneg_left hClose (sq_nonneg B)).trans ?_
  dsimp only [ε]
  rw [←mul_div_assoc,div_le_iff₀ (show (0:ℝ)<1+B^2 by positivity)]
  nlinarith

#print axioms isOpen_restConeStrict
#print axioms compactRestReference_isCompact
#print axioms compactRestReference_isStrict
#print axioms metricGramByPhysicalFrame_dist_bound
#print axioms uniform_nearby_frozen_rest_cones
end
end SAQG.Sections.Gravity.ReggeInterpolation
