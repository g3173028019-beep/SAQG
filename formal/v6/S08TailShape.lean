import S08Connection
import Atlas8Tail

/-! One fixed radius for *every* fine tail. The flat reference below
only supplies the mesh's orientation and frozen algebra. The physical
geodesic history is subsequently constructed from the actual metric. -/
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled GeodesicBVP RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 850

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

def nativeConstantEdge (g : EdgeMetric Coord) (x y : Coord) : UniformChart ℝ Coord where
  scale _ := 1
  origin _ := x
  direction _ := y-x
  Γ _ := 0
  g _ := g
  Γ_cont _ := continuous_const
  A := ‖y-x‖
  R := 1
  b := 1
  K := 0
  L := 0
  A_nonneg := norm_nonneg _
  R_nonneg := zero_le_one
  b_nonneg := zero_le_one
  K_nonneg := le_rfl
  L_nonneg := le_rfl
  direction_bound _ := le_rfl
  scale_bound _ := by simp
  coefficient_bound _ _ _ := le_of_eq ContinuousLinearMap.opNorm_zero
  coefficient_lip _ _ _ _ _ := by rw [sub_zero,zero_mul]; exact le_of_eq ContinuousLinearMap.opNorm_zero
  strictly_into_ball := by simp
  contract := by simp

def nativeConstantHistory (signed : NativeSignedMesh R) (g : EdgeMetric Coord)
    (sym : SymEdge g) : PhysicalGeodesicHistory R := by
  classical
  let sign (n : ℕ) (h : H n) (i : Fin ((R.registry n).walk h).length) :=
    let X := (R.registry n).indexedIncidence h
    decide (0<SignedGramAngle.orientedArea (X i).ray (X (finRotate _ i)).ray)
  exact
    { g:=fun _=>g
      Γ:=fun _=>0
      metric_symm:=fun _=>sym
      connection_koszul:=by
        intro t x u v w
        simp
      edge:=fun n q i j=>nativeConstantEdge g ((R.cell n q).S.vertex i) ((R.cell n q).S.vertex j)
      metric:=fun _ _ _ _=>rfl
      connection:=fun _ _ _ _=>rfl
      start:=fun _ _ _ _ _=>rfl
      direction:=fun _ _ _ _ _=>one_smul _ _
      pos:=sign
      orientation_registered:=by
        intro n h i X d
        change if decide (0<d) then 0<d else d<0
        by_cases hd : 0<d
        · simp [hd]
        · have lt : d<0 := lt_of_le_of_ne (le_of_not_gt hd) (signed n h i)
          simp [hd,lt] }

theorem native_registered_tail_shape (signed : NativeSignedMesh R)
    (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (C : ℝ) (hC : 0<C) (S : UniformCausalShape R)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U) :
    ∃ ε>0, ∃ D≥0, ∀ (k : ℕ) (G : PhysicalGeodesicHistory (R.actualTail k)) (T₀ : ℝ),
    (∀ t∈Icc (-T₀) T₀,∀ x∈U,‖G.g (t,x)-flatPairContinuous‖≤ε) →
    Nonempty (FrozenShapeClass G (fun n=>z (n+k)) T₀ D) ∧
    ∀ n h t,t∈Ioo (-T₀) T₀ →
      PhysicalFrozenTaylorAdmissible G n h t (R.hingeSample z (n+k) h) := by
  let ref := nativeConstantHistory signed flatPairContinuous (fun x y=>flatPair_comm x y)
  obtain ⟨W,A,cW,cA,w,a,wb,ab,ws,as₀⟩ := native_compact_template ref z hz C hC S shape U hU scope
  obtain ⟨εf,hf,frozen⟩ := native_uniform_frozen_admissibility S ref C hC shape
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
  let WX : EdgeData × NativeWedgeMark → WedgeGram :=
    fun p=>p.2.2 (p.1 + nativeFlatLengths p.2)
  let AX : (Fin 3→ℝ) × NativeAreaMark→ℝ :=
    fun p=>gramDet (p.1 + nativeFlatTriple p.2)
  have ow : Continuous WX := (continuous_snd.comp continuous_snd).clm_apply
    (continuous_fst.add (wl.comp continuous_snd))
  have oa : Continuous AX := aC.comp (continuous_fst.add (al.comp continuous_snd))
  obtain ⟨εw,ew,jw⟩ := native_uniform_shift W cW (WX ⁻¹' wedgeStrict)
    (isOpen_wedgeStrict.preimage ow) (fun q hq=>by simpa only [mem_preimage,WX,zero_add] using ws q hq)
  obtain ⟨εa,ea,ja⟩ := native_uniform_shift A cA {p | 0<AX p}
    (isOpen_lt continuous_const oa) (fun q hq=>by simpa only [mem_ofPred_eq,AX,zero_add] using as₀ q hq)
  let ε := min εf (min εw εa)
  have hε := lt_min hf (lt_min ew ea)
  obtain ⟨M,hM⟩ := hU.bddAbove_image (continuousOn_id (s:=U)).norm
  let D := max M 0
  have box (p : NativeEdgeMark) (hp : p∈nativeEdgeBox U) : nativeMarkBox D p :=
    ⟨(hM (mem_image_of_mem _ hp.1)).trans (le_max_left _ _),
      mem_closedBall_zero_iff.mp hp.2.1,mem_closedBall_zero_iff.mp hp.2.2⟩
  refine ⟨ε,hε,D,le_max_right _ _,?_⟩
  intro k G T₀ near
  have motion (p : NativeEdgeMark) (hp : p∈nativeEdgeBox U) (t : ℝ) (ht : t∈Icc (-T₀) T₀) :
      ‖frozenMarkEnergy G p t-nativeFlatEdge p‖≤ε :=
    native_edge_motion G p t ε (box p hp).2.2 (near t ht _ hp.1)
  constructor
  · refine ⟨⟨W,A,cW,cA,(fun n=>w (n+k)),(fun n=>a (n+k)),fun q hq j k=>box _ (wb q hq j k),
        fun q hq j=>box _ (ab q hq j),?_,?_⟩⟩
    · intro q hq t ht
      let x : EdgeData := fun j k => frozenMarkEnergy G (q.1 j k) t
      have norm : ‖x-nativeFlatLengths q‖≤ε :=
        (pi_norm_le_iff_of_nonneg hε.le).mpr (fun j =>
          (pi_norm_le_iff_of_nonneg hε.le).mpr (fun k => motion _ (wb q hq j k) t ht))
      have Z := jw q hq (x-nativeFlatLengths q)
        (norm.trans ((min_le_right _ _).trans (min_le_left _ _)))
      change q.2 (x-nativeFlatLengths q+nativeFlatLengths q)∈wedgeStrict at Z
      rwa [sub_add_cancel] at Z
    · intro q hq t ht
      let x : Fin 3→ℝ := fun j => frozenMarkEnergy G (q j) t
      have norm : ‖x-nativeFlatTriple q‖≤ε :=
        (pi_norm_le_iff_of_nonneg hε.le).mpr (fun j => motion _ (ab q hq j) t ht)
      have Z := ja q hq (x-nativeFlatTriple q)
        (norm.trans ((min_le_right _ _).trans (min_le_right _ _)))
      change 0<gramDet (x-nativeFlatTriple q+nativeFlatTriple q) at Z
      rwa [sub_add_cancel] at Z
  · intro n h t ht
    let c := R.hingeSample z (n+k) h
    let F := nativeConstantHistory signed (G.g (t,c)) (G.metric_symm (t,c))
    have close : ‖F.g (t,c)-flatPairContinuous‖≤εf :=
      (near t (Ioo_subset_Icc_self ht) _ (native_anchor_mem z hz U scope (n+k) h)).trans
        (min_le_left _ _)
    have P := frozen F (n+k) h t c close
    exact ⟨P.length_domain,P.tangent_det,P.rest_cone,P.ray_spacelike⟩

#print axioms nativeConstantHistory
#print axioms native_registered_tail_shape
end
end SAQG.Sections.Gravity.ReggeInterpolation
