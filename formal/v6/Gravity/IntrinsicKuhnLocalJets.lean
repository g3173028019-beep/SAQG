import Gravity.IntrinsicKuhnRegistration
import Gravity.RegisteredAngleJets
import Gravity.RegisteredHingeArea
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Localize the actual intrinsic-angle branch before applying compact Taylor.
The auxiliary globally smooth extension is used only within its exact
agreement neighborhood, and is not declared to be the physical angle elsewhere. -/
namespace SAQG.Sections.Gravity.IntrinsicKuhnAngle
open Set Filter AffineStar FlatDevelopedJet GeodesicRescaled RegisteredHingeArea
open scoped Topology ContDiff
noncomputable section

theorem intrinsic_defect_cutoff :
    ∃ (D : Lengths → ℝ) (O : Set Lengths),
      ContDiff ℝ 5 D ∧ IsOpen O ∧ referenceLengths∈O ∧ Set.EqOn D defect O := by
  let good : Set Lengths := {Z | Strict Z}
  have hg : good∈𝓝 referenceLengths := reference_common_neighborhood
  obtain ⟨d,hd,hsub⟩ := Euclidean.nhds_basis_closedBall.mem_iff.1 hg
  let φ : ContDiffBump (toEuclidean referenceLengths) :=
    ⟨d/2,d,half_pos hd,half_lt_self hd⟩
  let f : Lengths → ℝ := φ ∘ toEuclidean
  let D : Lengths → ℝ := fun x => f x*defect x
  let O := Euclidean.ball referenceLengths (d/2)
  have hf : ContDiff ℝ 5 f := (φ.contDiff (n:=(5:ℕ∞))).comp (ContinuousLinearEquiv.contDiff toEuclidean)
  have hSupp : Function.support f ⊆ Euclidean.ball referenceLengths d := by
    intro x hx
    have hx' : toEuclidean x∈Function.support φ := hx
    rw [φ.support_eq] at hx'
    exact hx'
  have hTS : tsupport f ⊆ good := by
    have h := closure_mono hSupp
    rw [Euclidean.closure_ball _ hd.ne'] at h
    exact h.trans hsub
  refine ⟨D,O,contDiff_iff_contDiffAt.2 ?_,Euclidean.isOpen_ball,Euclidean.mem_ball_self (half_pos hd),?_⟩
  · intro x
    by_cases hx : x∈tsupport f
    · exact hf.contDiffAt.mul (defect_smooth_at x (hTS hx) 5)
    · have he : ∀ᶠ y in 𝓝 x, y∈(tsupport f)ᶜ :=
        (isClosed_tsupport f).isOpen_compl.mem_nhds hx
      apply (contDiffAt_const (c:=0)).congr_of_eventuallyEq
      filter_upwards [he] with y hy
      have hz : f y=0 := by
        by_contra hn
        exact hy (subset_tsupport f hn)
      simp [D,hz]
  · intro x hx
    have hm : toEuclidean x∈Metric.closedBall (toEuclidean referenceLengths) φ.rIn :=
      Metric.mem_closedBall.mpr (le_of_lt (show dist (toEuclidean x) (toEuclidean referenceLengths)<d/2 from hx))
    simp [D,f,φ.one_of_mem_closedBall hm]

abbrev VariationSlices := ℝ → UniformChart (ℝ × StarEdge) Coord

def exactLengthFamily (U : VariationSlices) (z : ShapeControl) : Lengths :=
  registeredActualLengths (U z.2) z.1

def exactKuhnDefect (U : VariationSlices) (z : ShapeControl) : ℝ :=
  defect (exactLengthFamily U z)

def matchedKuhnJets (U : VariationSlices) (B : ℝ → LinearStrain) : Prop :=
  ∀ t, registeredActualLengths (U t) 0=registeredMovedLengths (B t) 0 ∧
    HasDerivAt (registeredActualLengths (U t)) (registeredAffineJet (B t)) 0 ∧
    HasDerivAt (registeredMovedLengths (B t)) (registeredAffineJet (B t)) 0

theorem exact_length_at_zero (U : VariationSlices) (B : ℝ → LinearStrain)
    (hm : matchedKuhnJets U B) (t : ℝ) :
    exactLengthFamily U (0,t)=referenceLengths :=
  (hm t).1.trans (moved_zero (B t))

theorem exact_kuhn_defect_slice_C3 (U : VariationSlices) (a : ℝ)
    (hL : ContDiff ℝ 5 (exactLengthFamily U))
    (hs : ∀ t, Strict (exactLengthFamily U (a,t))) :
    ContDiff ℝ 3 (fun t => exactKuhnDefect U (a,t)) := by
  have hl : ContDiff ℝ 3 (fun t : ℝ => exactLengthFamily U (a,t)) :=
    (hL.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  refine contDiff_iff_contDiffAt.2 (fun t => ?_)
  exact (defect_smooth_at (exactLengthFamily U (a,t)) (hs t) 3).comp t hl.contDiffAt

theorem compact_agreement_tube (f : ShapeControl → Lengths) (hc : Continuous f)
    (hf : ∀ t, f (0,t)=referenceLengths) (T : ℝ) {O : Set Lengths}
    (ho : IsOpen O) (h0 : referenceLengths∈O) :
    ∃ δ : ℝ, 0<δ ∧ ∀ a∈Icc (-δ) δ, ∀ t∈Icc (-T) T, ∀ᶠ u in 𝓝 t, f (a,u)∈O := by
  have hbase : ({0} : Set ℝ) ×ˢ Icc (-T) T ⊆ f ⁻¹' O := by
    rintro ⟨a,t⟩ h
    have ha : a=0 := h.1
    change f (a,t)∈O
    rw [ha,hf]
    exact h0
  obtain ⟨u,v,hu,hv,huz,hvz,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (ho.preimage hc) hbase
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.1 (hu.mem_nhds (huz (mem_singleton 0)))
  refine ⟨r/2,half_pos hr,?_⟩
  intro a ha t ht
  have hau : a∈u := hR (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.2 ha).trans_lt (half_lt_self hr))
  filter_upwards [hv.mem_nhds (hvz ht)] with z hz
  exact hsub ⟨hau,hz⟩

/-- Actual length-only defect jets are O(a²) on the same strict reference
branch, through three variation derivatives. The radius is obtained from
compactness; it is not a hypothesis that local angle derivatives vanish. -/
theorem exact_kuhn_defect_variation_jets (U : VariationSlices) (B : ℝ → LinearStrain)
    (hMatch : matchedKuhnJets U B) (hLength : ContDiff ℝ 5 (exactLengthFamily U))
    (T : ℝ) (j : ℕ) (hj : j≤3) :
    ∃ δ C : ℝ, 0<δ ∧ 0≤C ∧ ∀ a∈Icc (-δ) δ, ∀ t∈Icc (-T) T,
      |iteratedDeriv j (fun u => exactKuhnDefect U (a,u)) t| ≤ C*a^2 := by
  obtain ⟨D,O,hD,hO,hOr,hEq⟩ := intrinsic_defect_cutoff
  obtain ⟨δ,hδ,hTube⟩ := compact_agreement_tube (exactLengthFamily U) hLength.continuous
    (exact_length_at_zero U B hMatch) T hO hOr
  have hReg (t : ℝ) : RegistersDevelopedAngle (B t) D := by
    have hMoved : ∀ᶠ a in 𝓝 (0:ℝ), registeredMovedLengths (B t) a∈O := by
      have hN : O∈𝓝 (registeredMovedLengths (B t) 0) := by rw [moved_zero]; exact hO.mem_nhds hOr
      exact (moved_lengths_continuous (B t)).continuousAt.eventually hN
    filter_upwards [registers_developed_angle (B t),hMoved] with a hR hM
    obtain ⟨S,n,u,v,hu,hv,he⟩ := hR
    exact ⟨S,n,u,v,hu,hv,(hEq hM).trans he⟩
  have hFD (t : ℝ) :
      HasFDerivAt D (fderiv ℝ D (registeredMovedLengths (B t) 0)) (registeredMovedLengths (B t) 0) :=
    (hD.differentiable (by norm_num) _).hasFDerivAt
  have hComp : ContDiff ℝ 5 (Function.uncurry (fun (_ : ℝ) => D)) :=
    hD.comp contDiff_snd
  obtain ⟨C,hC,hc⟩ := registered_defect_variation_jets U B (fun _ => D)
    (fun t => fderiv ℝ D (registeredMovedLengths (B t) 0)) hFD hReg hMatch hLength hComp δ T hδ.le j hj
  refine ⟨δ,C/2,hδ,by positivity,?_⟩
  intro a ha t ht
  have hEv : (fun u => actualRegisteredDefect U (fun _ => D) (a,u)) =ᶠ[𝓝 t]
      (fun u => exactKuhnDefect U (a,u)) := by
    filter_upwards [hTube a ha t ht] with z hz
    exact hEq hz
  rw [←hEv.iteratedDeriv_eq j]
  calc
    _ ≤ C*a^2/2 := hc a ha t ht
    _ = (C/2)*a^2 := by ring

/-- A template uses one and the same geodesic length family for angle and
area. The chosen three sides are the three actual hinge edges in cell zero;
an independent synthetic area is not allowed by the matching field. -/
structure KuhnJetTemplate where
  chart : VariationSlices
  strain : ℝ → LinearStrain
  first : matchedKuhnJets chart strain
  joint : ContDiff ℝ 5 (exactLengthFamily chart)
  side : Fin 3 → UniformChart ShapeControl Coord
  sideMatch : ∀ (i : Fin 3) p, (side i).normalizedEnergy p =
    exactLengthFamily chart p
      (cycleCell 0, (![0,0,2] : Fin 3 → Fin 5) i, (![2,4,4] : Fin 3 → Fin 5) i)
  sideSmooth : ∀ i, ContDiff ℝ 3 (side i).normalizedEnergy
  sidePos : ∀ p, 0<gramDet (actualNormalizedSides side p)
  test : ShapeControl → ℝ
  testSmooth : ContDiff ℝ 3 test

theorem KuhnJetTemplate.testAreaSlice_C3 (G : KuhnJetTemplate) (a : ℝ) :
    ContDiff ℝ 3 (fun t => scaledAreaWeight G.side G.test (a,t)) := by
  have h := areaWeight_C3 G.side G.test G.sideSmooth G.testSmooth G.sidePos
  exact contDiff_const.mul (h.comp (contDiff_const.prodMk contDiff_id))

theorem KuhnJetTemplate.actual_area_at (G : KuhnJetTemplate) (p : ShapeControl)
    (hp : ∀ i, (G.side i).scale p=p.1) :
    scaledAreaWeight G.side G.test p=G.test p*triangleArea (actualPhysicalSides G.side p) := by
  rw [actual_hinge_area_scaling G.side p hp]
  unfold scaledAreaWeight areaWeight
  ring

theorem KuhnJetTemplate.compact_weightedArea_variation_jets (G : KuhnJetTemplate)
    (A T : ℝ) (j : ℕ) (hj : j≤3) :
    ∃ C : ℝ, 0≤C ∧ ∀ a∈Icc (-A) A, ∀ t∈Icc (-T) T,
      |iteratedDeriv j (fun u => scaledAreaWeight G.side G.test (a,u)) t| ≤ C*a^2 := by
  obtain ⟨C,hC,h⟩ := weighted_area_jet_bound G.side G.test G.sideSmooth G.testSmooth G.sidePos
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-A) A ×ˢ Icc (-T) T)) j hj
  exact ⟨C,hC,fun a ha t ht => h (a,t) ⟨ha,ht⟩⟩

end
end SAQG.Sections.Gravity.IntrinsicKuhnAngle
