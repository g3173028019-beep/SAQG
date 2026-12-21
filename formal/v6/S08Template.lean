import S08Margins

/-! A compact set of *all* admissible marked normalized shapes on the
working patch. It is built from the registered flat facet margin, not
from a supplied family of smooth local solutions or derivative bounds. -/
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 750

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

def nativeEdgeBox (U : Set Coord) : Set NativeEdgeMark :=
  U ×ˢ (closedBall (0:Coord) 1 ×ˢ closedBall (0:Coord) 1)

theorem native_anchor_mem (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (U : Set Coord) (scope : ∀ n,R.domain n⊆U) (n : ℕ) (h : H n) :
    R.hingeSample z n h∈U := by
  let i := (R.registry n).headIndex h
  apply scope n
  apply mem_iUnion.mpr
  refine ⟨R.incidentCell n h i,?_⟩
  rw [R.incidentCell_matches]
  exact ((R.registry n).indexedIncidence h i).triangle_in_after_simplex (z n h) (hz n h)

theorem native_compact_template (G : PhysicalGeodesicHistory R)
    (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (C : ℝ) (hC : 0<C) (S : UniformCausalShape R)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U) :
    ∃ W : Set NativeWedgeMark, ∃ A : Set NativeAreaMark, IsCompact W ∧ IsCompact A ∧
      (∀ n h i,nativeWedgeMark R z n h i∈W) ∧ (∀ n h,nativeAreaMark R z n h∈A) ∧
      (∀ q∈W,∀ j k,q.1 j k∈nativeEdgeBox U) ∧ (∀ q∈A,∀ j,q j∈nativeEdgeBox U) ∧
      (∀ q∈W,q.2 (nativeFlatLengths q)∈wedgeStrict) ∧
      (∀ q∈A,0<gramDet (nativeFlatTriple q)) := by
  obtain ⟨Cg,μ,L,hμ,_,wedge,area⟩ := native_flat_shape_bounds G z C hC S shape
  have cB : IsCompact (nativeEdgeBox U) :=
    hU.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let B := {q : Vtx→Vtx→NativeEdgeMark | ∀ j k,q j k∈nativeEdgeBox U}
  have cB₂ : IsCompact B := isCompact_pi_infinite
    (s:=fun _ : Vtx=>{q : Vtx→NativeEdgeMark | ∀ k,q k∈nativeEdgeBox U})
    (fun _=>isCompact_pi_infinite (s:=fun _ : Vtx=>nativeEdgeBox U) (fun _=>cB))
  let Y := B ×ˢ closedBall (0:EdgeData→L[ℝ]WedgeGram) L
  let Z := {q : NativeAreaMark | ∀ j,q j∈nativeEdgeBox U}
  have cY : IsCompact Y := cB₂.prod (isCompact_closedBall _ _)
  have cZ : IsCompact Z :=
    isCompact_pi_infinite (s:=fun _ : Fin 3=>nativeEdgeBox U) (fun _=>cB)
  have cl : Continuous nativeFlatEdge := by
    have V : Continuous (fun p : NativeEdgeMark=>p.2.2) := continuous_snd.comp continuous_snd
    exact (flatPairContinuous.continuous.comp V).clm_apply V
  have wl : Continuous nativeFlatLengths :=
    continuous_pi fun j=>continuous_pi fun k=>cl.comp
      ((continuous_apply k).comp ((continuous_apply j).comp continuous_fst))
  have al : Continuous nativeFlatTriple := continuous_pi fun j=>cl.comp (continuous_apply j)
  have aC : Continuous gramDet := by
    have Y (i : Fin 3) : Continuous fun q : Fin 3→ℝ => q i := continuous_apply i
    exact ((Y 0).mul (Y 1)).sub ((((Y 0).add (Y 1)).sub (Y 2)).div_const 2 |>.pow 2)
  let GR : NativeWedgeMark→WedgeGram := fun q=>q.2 (nativeFlatLengths q)
  have gc : Continuous GR := continuous_snd.clm_apply wl
  let W := Y ∩ (GR ⁻¹' compactWedgeClass Cg μ)
  let A := Z ∩ {q | μ≤gramDet (nativeFlatTriple q)}
  have cW : IsCompact W := cY.inter_right ((compactWedgeClass_isCompact Cg μ hμ).isClosed.preimage gc)
  have cA : IsCompact A := cZ.inter_right (isClosed_le continuous_const (aC.comp al))
  have wb (n : ℕ) (h : H n) (i : Fin ((R.registry n).walk h).length) (j k : Vtx) :
      (nativeWedgeMark R z n h i).1 j k∈nativeEdgeBox U := by
    obtain ⟨p,d⟩ := native_wedge_direction_box (R:=R) z hz n h i j k
    exact ⟨native_anchor_mem z hz U scope n h,mem_closedBall_zero_iff.mpr p,mem_closedBall_zero_iff.mpr d⟩
  have ab (n : ℕ) (h : H n) : nativeAreaMark R z n h∈Z := by
    intro j
    let i := (R.registry n).headIndex h
    let X := (R.registry n).indexedIncidence h i
    have l (u v : Option (Fin 2)) := wb n h i (X.afterHingeVertex u) (X.afterHingeVertex v)
    fin_cases j
    · exact l none (some 0)
    · exact l none (some 1)
    · exact l (some 0) (some 1)
  exact ⟨W,A,cW,cA,
    fun n h i=>⟨⟨wb n h i,mem_closedBall_zero_iff.mpr (wedge n h i).1⟩,(wedge n h i).2⟩,
    fun n h=>⟨ab n h,area n h⟩,fun _ hq=>hq.1.1,fun _ hq=>hq.1,
    fun _ hq=>compactWedgeClass_isStrict Cg μ hμ hq.2,fun _ hq=>hμ.trans_le hq.2⟩

theorem native_uniform_shift {Y V : Type} [TopologicalSpace Y] [NormedAddCommGroup V]
    (K : Set Y) (c : IsCompact K) (O : Set (V×Y)) (op : IsOpen O)
    (initial : ∀q∈K,((0:V),q)∈O) :
    ∃ ε>0,∀q∈K,∀v : V,‖v‖≤ε→(v,q)∈O := by
  have sub : ({0} : Set V) ×ˢ K ⊆ O := by
    rintro ⟨v,q⟩ ⟨hv,hq⟩
    have : v=0 := hv
    subst v
    exact initial q hq
  obtain ⟨u,w,ou,_,hu,hw,J⟩ := generalized_tube_lemma isCompact_singleton c op sub
  obtain ⟨d,hd,W⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds (hu (mem_singleton (0:V))))
  exact ⟨d/2,half_pos hd,fun q hq v hv =>
    J ⟨W (mem_ball_zero_iff.mpr (hv.trans_lt (half_lt_self hd))),hw hq⟩⟩

#print axioms native_anchor_mem
#print axioms native_compact_template
#print axioms native_uniform_shift
end
end SAQG.Sections.Gravity.ReggeInterpolation
