import S08Template

/-! Derive the strict frozen branch, the compact time-dependent shape
class and the two strict Gram tubes from a common geometric margin.
Only the background metric must stay in a fixed local neighborhood. -/
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 750

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

theorem native_edge_motion (G : PhysicalGeodesicHistory R) (p : NativeEdgeMark) (t ε : ℝ)
    (hd : ‖p.2.2‖≤1) (small : ‖G.g (t,p.1)-flatPairContinuous‖≤ε) :
    ‖frozenMarkEnergy G p t-nativeFlatEdge p‖≤ε := by
  let d := p.2.2
  let L := G.g (t,p.1)-flatPairContinuous
  change ‖L d d‖≤ε
  calc
    _ ≤ ‖L d‖*‖d‖ := (L d).le_opNorm d
    _ ≤ ‖L d‖*1 := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = ‖L d‖ := mul_one _
    _ ≤ ‖L‖*‖d‖ := L.le_opNorm d
    _ ≤ ‖L‖*1 := mul_le_mul_of_nonneg_left hd (norm_nonneg L)
    _ ≤ ε := by rw [mul_one]; exact small

/-- Uniform in the metric history. Adapted from
UniformCausalShape.uniform_actual_frozen_admissibility. The auxiliary
reference supplies only the signs of the registered circuit. -/
theorem native_uniform_frozen_admissibility
    (Ash : UniformCausalShape R) (ref : PhysicalGeodesicHistory R) (C : ℝ) (hC : 0<C)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    ∃ ε>0,∀ (G : PhysicalGeodesicHistory R) n h t c,‖G.g (t,c)-flatPairContinuous‖≤ε →
      PhysicalFrozenTaylorAdmissible G n h t c := by
  obtain ⟨Cg,μ,A,hμ,hA,prim,coef⟩ := Ash.uniform_flat_primitive_wedges ref C hC shape
  obtain ⟨δ,hδ,all⟩ := actual_circuit_uniform_physical_Gram_taylor_ball Cg μ A hμ hA
  obtain ⟨_,_,Hball⟩ := all 0
  obtain ⟨s,hs,Hrest⟩ := Ash.uniform_registered_frozen_rest_cone ref C hC shape
  let ε := min δ s
  have hε : 0<ε := lt_min hδ hs
  refine ⟨ε,hε,?_⟩
  intro G n h t c hg
  let D := R.registry n
  let P := physicalAnchor D.A (D.ref h)
  let X := D.indexedIncidence h
  let next := finRotate (D.walk h).length
  let a := D.localHingeScale h
  let i₀ := D.headIndex h
  let ℓ := G.taylorFrozenLengths n h t c
  let g := G.g (t,c)
  let γ := edgeMetricBilinForm g
  let x := P.triangle.tangent (refAxis 0)
  let y := P.triangle.tangent (refAxis 1)
  let e₀ : NVec ℝ := ⟨1,0⟩
  let e₁ : NVec ℝ := ⟨0,1⟩
  have ha : a≠0 := (D.localHingeScale_pos h).ne'
  have hSym : ∀ u v,g u v=g v u := G.metric_symm (t,c)
  have hSγ : ∀ u v,γ u v=γ v u := hSym
  have hgδ : ‖g-flatPairContinuous‖≤δ := hg.trans (min_le_left _ _)
  have hgs : ‖g-flatPairContinuous‖≤s := hg.trans (min_le_right _ _)
  have hL : ℓ=normalizedConstantMetricData X a g := G.taylorFrozenLengths_eq_constant n h t c
  have hD (i : Fin (D.walk h).length) : a^2 • ℓ i=(X i).after.constantSquaredEdge γ := by
    rw [hL]
    change a^2 • ((a^2)⁻¹ • (X i).after.constantSquaredEdge γ) = _
    rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ha),one_smul]
  have hNear : ℓ∈closedBall (R.taylorFlatLengths n h) δ :=
    mem_closedBall.2 (by rw [dist_eq_norm]; exact (G.frozenLengths_sub_flat_bound n h t c).trans hgδ)
  have hSG : ℓ∈actualCircuitPhysicalGramDomain X next a :=
    (Hball X next (G.pos n h) a ha _ (prim n h) (coef n h) ℓ hNear).1
  have hDom : ℓ∈normalizedCircuitDomain X next a :=
    (physical_circuit_domain_eq_normalized_actual X next a ha) ▸ hSG
  have hW (i : Fin (D.walk h).length) :
      a^2 • ℓ i∈P.strictEdgeWedge (X i).after (X i).ray (X (next i)).ray := mem_iInter.1 hDom i
  have hT : tangentPairDet γ x y≠0 := by
    have hd : P.edgeTangentDet (X i₀).after (a^2 • ℓ i₀)≠0 := (hW i₀).1
    rw [hD i₀] at hd
    let S := (X i₀).after
    let b := metricFromSquaredEdges S (S.constantSquaredEdge γ)
    change b x x*b y y-(b x y)^2≠0 at hd
    have hmetric (u v : Coord) : b u v=γ u v :=
      metricFromSquaredEdges_constant S (X i₀).after_size γ hSγ u v
    rw [hmetric x x,hmetric y y,hmetric x y] at hd
    exact hd
  have hSp (i : Fin (D.walk h).length) :
      0<P.constantSchur γ (X i).ray (X i).ray := by
    have hp : 0<P.actualEdgeSchur (X i).after (a^2 • ℓ i) (X i).ray (X i).ray := (hW i).2.2.1
    rw [hD i,P.actualConstantSchur (X i).after (X i).after_size γ hSγ] at hp
    exact hp
  let M := metricGramByPhysicalFrame (P.centeredRestFrame a) g
  have hR : M∈restConeStrict := Hrest n h g hgs
  have hp : wedgeNormalPacket M=
      (P.constantSchur γ e₀ e₀,P.constantSchur γ e₁ e₁,P.constantSchur γ e₀ e₁) :=
    P.rest_frame_packet_eq_constantSchur (X i₀).after (X i₀).after_size a ha g hSym
  have hA0 : wedgeSchur M 2 2=P.constantSchur γ e₀ e₀ := congrArg Prod.fst hp
  have hB0 : wedgeSchur M 2 3=P.constantSchur γ e₀ e₁ := congrArg (fun z : WedgePacket => z.2.2) hp
  have hC0 : wedgeSchur M 3 3=P.constantSchur γ e₁ e₁ := congrArg (fun z : WedgePacket => z.2.1) hp
  have hCone : P.constantSchur γ e₀ e₀<0 ∧
      0<P.constantSchur γ e₁ e₁-(P.constantSchur γ e₀ e₁)^2/P.constantSchur γ e₀ e₀ := by
    rw [←hA0,←hB0,←hC0]
    exact hR.2
  exact ⟨hDom,hT,hCone,hSp⟩

theorem native_registered_shape (ref : PhysicalGeodesicHistory R)
    (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (C : ℝ) (hC : 0<C) (S : UniformCausalShape R)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ]Coord)‖≤C)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U) :
    ∃ ε>0, ∃ D≥0, ∀ (G : PhysicalGeodesicHistory R) (T₀ : ℝ),
    (∀ t∈Icc (-T₀) T₀,∀ x∈U,‖G.g (t,x)-flatPairContinuous‖≤ε) →
    Nonempty (FrozenShapeClass G z T₀ D) ∧
    ∀ n h t,t∈Ioo (-T₀) T₀ →
      PhysicalFrozenTaylorAdmissible G n h t (R.hingeSample z n h) := by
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
  intro G T₀ near
  have motion (p : NativeEdgeMark) (hp : p∈nativeEdgeBox U) (t : ℝ) (ht : t∈Icc (-T₀) T₀) :
      ‖frozenMarkEnergy G p t-nativeFlatEdge p‖≤ε :=
    native_edge_motion G p t ε (box p hp).2.2 (near t ht _ hp.1)
  constructor
  · refine ⟨⟨W,A,cW,cA,w,a,fun q hq j k=>box _ (wb q hq j k),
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
    exact frozen G n h t _ ((near t (Ioo_subset_Icc_self ht) _
      (native_anchor_mem z hz U scope n h)).trans (min_le_left _ _))

#print axioms native_edge_motion
#print axioms native_uniform_frozen_admissibility
#print axioms native_registered_shape
end
end SAQG.Sections.Gravity.ReggeInterpolation
