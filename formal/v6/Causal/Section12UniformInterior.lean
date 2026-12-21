import Causal.Section12NativeShiftedGram
/-! The whole strict closed-star branch admits a single near-axis region
for ALL finite widths, with no positive lower bound on y-x. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 450000

theorem native_interior_width_transport {x y X Y h b : ℝ} (W : x<y) (V : X<Y)
    (A : 0<lineA b) (C : ClosedBranchAt (lateralLineRegistration x y h b)) :
    ClosedBranchAt (lateralLineRegistration X Y h b) := by
  let d := lateralLineRegistration x y h b
  let e := lateralLineRegistration X Y h b
  have P (i j): registeredPoleGram e i j=registeredPoleGram d i j := by
    dsimp [d,e];rw [native_tilted_first_gram V A.ne',native_tilted_first_gram W A.ne']
  have S (i j k) : registeredStarGram e i j k=registeredStarGram d i j k := by
    unfold registeredStarGram starGramOf;simp only [P]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [native_tilted_pole_square];exact mul_pos (sq_pos_of_pos (sub_pos.mpr V)) A
  · intro i
    refine ⟨?_,?_⟩
    · change 0<registeredPoleGram e _ _;rw [P];exact (C.1.2 i).1
    intro a b
    have F := (C.1.2 i).2 a b
    change 0<eqRaySq e i a ∧ 0<eqPoleSq e i b ∧ 0<eqGap e i a b
    unfold eqGap eqRaySq eqPoleSq eqCross
    simp only [S]
    exact F
  · intro p
    refine ⟨?_,?_⟩
    · change 0<registeredPoleGram e _ _;rw [P];exact (C.2 p).1
    · intro k
      have F := (C.2 p).2 k
      change 0<polarRayU e p k ∧ 0<polarRayV e p k ∧ 0<polarGap e p k
      unfold polarGap polarRayU polarRayV polarCross
      simp only [S]
      exact F

theorem lineA_near_origin_pos : ∀ᶠ hb : ℝ×ℝ in 𝓝 (0,0), 0<lineA hb.2 := by
  have V : Continuous (fun hb : ℝ×ℝ => lineA hb.2) := by
    unfold lineA lineVel middleMetricLinear;dsimp only [LinearMap.coe_mk,AddHom.coe_mk,
      referenceMetric,referenceTiltForm,obliqueEuclidean];fun_prop
  exact V.continuousAt.eventually (eventually_gt_nhds (show (0:ℝ)<lineA ((0,0):ℝ×ℝ).2 by
    norm_num [lineA,lineVel,middleMetricLinear,referenceMetric,referenceAlpha,referenceTiltForm,obliqueEuclidean]))

theorem native_closed_branch_uniform_width :
    ∀ᶠ hb : ℝ×ℝ in 𝓝 (0,0), ∀ X Y : ℝ, X<Y→ClosedBranchAt (lateralLineRegistration X Y hb.1 hb.2) := by
  have p := native_tilted_branches_open (x:=1) (y:=2) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [p,lineA_near_origin_pos] with hb c a X Y w
  exact native_interior_width_transport (by norm_num : (1:ℝ)<2) w a c.1

#print axioms native_interior_width_transport
#print axioms lineA_near_origin_pos
#print axioms native_closed_branch_uniform_width
end
end SAQG.Causal.FacetTransport
