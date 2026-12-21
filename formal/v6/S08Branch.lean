import S08Registration

/-! §8.5. Uniform strictity is a compact *frozen* test on the
normalized geometry. Compactness and continuity then supply a common
physical scale window for all the moving geodesic data. -/
open Filter Set MeasureTheory
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 750

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

def frozenMarkEnergy (G : PhysicalGeodesicHistory R) (p : NativeEdgeMark) (t : ℝ) : ℝ :=
  G.g (t,p.1) p.2.2 p.2.2

def nativeMarkBox (C : ℝ) (p : NativeEdgeMark) : Prop :=
  ‖p.1‖≤C ∧ ‖p.2.1‖≤1 ∧ ‖p.2.2‖≤1

/-- A compact shape class of normalized directed controls, with the
signed Gram map retained. No geodesic, time derivative, weak estimate
or compatibility with any auxiliary chart occurs in these data. -/
structure FrozenShapeClass (G : PhysicalGeodesicHistory R) (z : ∀ n,H n→Ref 2)
    (T₀ C : ℝ) where
  wedge : Set NativeWedgeMark
  area : Set NativeAreaMark
  compactW : IsCompact wedge
  compactA : IsCompact area
  containsW : ∀ n h i,nativeWedgeMark R z n h i∈wedge
  containsA : ∀ n h,nativeAreaMark R z n h∈area
  boundedW : ∀ q∈wedge,∀ j k,nativeMarkBox C (q.1 j k)
  boundedA : ∀ q∈area,∀ j,nativeMarkBox C (q j)
  strictW : ∀ q∈wedge,∀ t∈Icc (-T₀) T₀,
    q.2 (fun j k=>frozenMarkEnergy G (q.1 j k) t)∈wedgeStrict
  strictA : ∀ q∈area,∀ t∈Icc (-T₀) T₀,
    0<gramDet (fun i=>frozenMarkEnergy G (q i) t)

theorem native_scale_zero (G : PhysicalGeodesicHistory R) (T₀ C : ℝ)
    (W : ActualCommonPrimitiveChart G.Γ G.g T₀ C 1 1)
    (p : NativeEdgeMark) (hp : nativeMarkBox C p) (t : ℝ) (ht : t∈Icc (-T₀) T₀) :
    W.U.normalizedEnergy (0,(p,t))=frozenMarkEnergy G p t := by
  obtain ⟨s,o,d,_,g⟩ := W.register 0 p.1 p.2.1 p.2.2 t
    (by simpa only [abs_zero] using W.positive.le) hp.1 hp.2.1 hp.2.2 (abs_le.mpr ht)
  rw [W.U.normalizedEnergy_zero _ s,o,zero_smul,add_zero,d,g]
  rfl

theorem native_strict_scale_window
    (G : PhysicalGeodesicHistory R) (z : ∀ n,H n→Ref 2) (T₀ C : ℝ)
    (W : ActualCommonPrimitiveChart G.Γ G.g T₀ C 1 1)
    (K : FrozenShapeClass G z T₀ C) :
    ∃ A>0,A≤W.δ ∧
      (∀ a∈Icc (-A) A,∀ q∈K.wedge,∀ t∈Icc (-T₀) T₀,
        commonActualWedgeGram W.U (a,(q,t))∈wedgeStrict) ∧
      (∀ a∈Icc (-A) A,∀ q∈K.area,∀ t∈Icc (-T₀) T₀,
        0<gramDet (physicalTriple W.U ((a,q),t))) := by
  have w5 := commonActualWedgeGram_C5 W.U W.joint_normalized_C5
  have WK : IsCompact (K.wedge ×ˢ Icc (-T₀) T₀) := K.compactW.prod isCompact_Icc
  have ZW (p : NativeWedgeMark × ℝ) (hp : p∈K.wedge ×ˢ Icc (-T₀) T₀) :
      ((0:ℝ),p)∈commonActualWedgeGram W.U ⁻¹' wedgeStrict := by
    have eq : commonWedgeLengths W.U 0 p.1 p.2 =
        (fun j k => frozenMarkEnergy G (p.1.1 j k) p.2) := by
      funext j k
      exact native_scale_zero G T₀ C W _ (K.boundedW _ hp.1 j k) _ hp.2
    change p.1.2 (commonWedgeLengths W.U 0 p.1 p.2)∈wedgeStrict
    rw [eq]
    exact K.strictW _ hp.1 _ hp.2
  obtain ⟨Aw,hw,w⟩ := zero_scale_open_strip WK (isOpen_wedgeStrict.preimage w5.continuous) ZW
  let F : ℝ × (NativeAreaMark × ℝ) → Fin 3 → ℝ :=
    fun p => physicalTriple W.U ((p.1,p.2.1),p.2.2)
  have FC : Continuous F := (physicalTriple_smooth W.U W.joint_normalized_C5).continuous.comp
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  have AK : IsCompact (K.area ×ˢ Icc (-T₀) T₀) := K.compactA.prod isCompact_Icc
  have GC : Continuous gramDet := by
    have Y (i : Fin 3) : Continuous fun q : Fin 3→ℝ => q i := continuous_apply i
    exact ((Y 0).mul (Y 1)).sub ((((Y 0).add (Y 1)).sub (Y 2)).div_const 2 |>.pow 2)
  have op : IsOpen {p | 0<gramDet (F p)} := isOpen_lt continuous_const (GC.comp FC)
  have ZA (p : NativeAreaMark × ℝ) (hp : p∈K.area ×ˢ Icc (-T₀) T₀) :
      ((0:ℝ),p)∈{u | 0<gramDet (F u)} := by
    have eq : F (0,p)=(fun j => frozenMarkEnergy G (p.1 j) p.2) := by
      funext j
      exact native_scale_zero G T₀ C W _ (K.boundedA _ hp.1 j) _ hp.2
    change 0<gramDet (F (0,p))
    rw [eq]
    exact K.strictA _ hp.1 _ hp.2
  obtain ⟨Aa,ha,v⟩ := zero_scale_open_strip AK op ZA
  let A := min W.δ (min Aw Aa)
  have sw : A≤Aw := (min_le_right _ _).trans (min_le_left _ _)
  have sa : A≤Aa := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨A,lt_min W.positive (lt_min hw ha),min_le_left _ _,?_,?_⟩
  · intro a h q hq t ht
    exact w a (abs_le.mp ((abs_le.mpr h).trans sw)) (q,t) ⟨hq,ht⟩
  · intro a h q hq t ht
    exact v a (abs_le.mp ((abs_le.mpr h).trans sa)) (q,t) ⟨hq,ht⟩

theorem native_hinge_jets
    (G : PhysicalGeodesicHistory R) (g6 : ContDiff ℝ 6 G.g)
    (nd : ∀ p,(frozenCovectorMatrix (G.g p)).det≠0)
    (z : ∀ n,H n→Ref 2) (hz : ∀ n h,z n h∈solid 2)
    (T₀ C r : ℝ) (hC : 0≤C) (hT : 0≤T₀) (hrt : r<T₀)
    (anchor : ∀ n h,‖R.hingeSample z n h‖≤C)
    (K : FrozenShapeClass G z T₀ C) (N : ℕ)
    (star : ∀ n h,((R.registry n).walk h).length≤N)
    (frozen : ∀ n h t,t∈Ioo (-T₀) T₀ →
      PhysicalFrozenTaylorAdmissible G n h t (R.hingeSample z n h)) :
    ∃ δ>0, ∃ A≥0, ∃ B≥0, ∀ n h,(R.registry n).localHingeScale h≤δ→∀ t,|t|≤r→
      (ContDiffAt ℝ 3 (G.hingeArea n h) t ∧ ∀ j≤(3:ℕ),
        |iteratedDeriv j (G.hingeArea n h) t|≤A*((R.registry n).localHingeScale h)^2) ∧
      (ContDiffAt ℝ 3 (G.hingeDefect n h) t ∧ ∀ j≤(3:ℕ),
        |iteratedDeriv j (G.hingeDefect n h) t|≤B*((R.registry n).localHingeScale h)^2) := by
  obtain ⟨W⟩ := original_smooth_metric_common_BVP G g6 nd T₀ C 1 1 hT hC zero_le_one zero_le_one
  obtain ⟨δ,hδ,cap,ws,as₀⟩ := native_strict_scale_window G z T₀ C W K
  have g1 : ContDiff ℝ 1 G.g := g6.of_le (by decide)
  have reg (n : ℕ) (h : H n) (ha : (R.registry n).localHingeScale h≤δ)
      (t : ℝ) (ht : t∈Ioo (-T₀) T₀) :=
    native_chart_circuit G g1 z hz T₀ C W anchor n h (ha.trans cap)
      t (abs_le.mpr (Ioo_subset_Icc_self ht))
  obtain ⟨B,hB,J⟩ := fine_circuit_C3_and_jets W.U G (nativeWedgeMark R z)
    (R.hingeSample z) K.wedge K.compactW δ T₀ r hδ hrt N star K.containsW
    (fun _ _ _ => rfl) W.smooth_scale W.smooth_origin W.smooth_direction
    W.smooth_connection W.smooth_metric ws
    (fun n h ha t ht => (reg n h ha t ht).1)
    (fun n h ha t ht => (reg n h ha t ht).2)
    (fun n h t _ => (g1.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by decide) (R.hingeSample z n h))
    (fun _ _ _ _ => nd _) frozen
  obtain ⟨A,hA,L⟩ := fine_area_C3_and_jets W.U G W.joint_normalized_C5
    (nativeAreaMark R z) K.area K.compactA K.containsA δ T₀ r hδ hrt as₀
    (fun n h ha t ht => native_area_readback G z W.U n h t (reg n h ha t ht).1)
  exact ⟨δ,hδ,A,hA,B,hB,fun n h ha t ht => ⟨L n h ha t ht,J n h ha t ht⟩⟩

#print axioms native_scale_zero
#print axioms native_strict_scale_window
#print axioms native_hinge_jets
end
end SAQG.Sections.Gravity.ReggeInterpolation
