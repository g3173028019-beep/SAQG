import Gravity.Section08ActualNormalizedAreaJets

/-! §8.5. Compact strict data are only required at scale zero. One open
tube suffices for all sufficiently fine hinges. The three area sides use
the same rescaled boundary-value problem as the angle. -/
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem zero_scale_open_strip {Y : Type} [TopologicalSpace Y]
    {K : Set Y} (compact : IsCompact K) {O : Set (ℝ × Y)}
    (op : IsOpen O) (zero : ∀ p∈K, ((0:ℝ),p)∈O) :
    ∃ A>0, ∀ a∈Icc (-A) A, ∀ p∈K, (a,p)∈O := by
  have sub : ({0} : Set ℝ) ×ˢ K ⊆ O := by
    rintro ⟨a,p⟩ ⟨ha,hp⟩
    have : a=0 := ha
    subst a
    exact zero p hp
  obtain ⟨u,v,ou,_,hu,hv,J⟩ := generalized_tube_lemma isCompact_singleton compact op sub
  obtain ⟨d,hd,W⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds (hu (mem_singleton (0:ℝ))))
  refine ⟨d/2,half_pos hd,?_⟩
  intro a ha p hp
  have less := (abs_le.mpr ha).trans_lt (half_lt_self hd)
  exact J ⟨W (mem_ball_zero_iff.mpr (by rwa [Real.norm_eq_abs])),hv hp⟩

-- The following two elementary Gram lemmas are from the supplied
-- Gravity.Section08ActualNormalizedAreaJets (private there).
private theorem s08_triangleArea_open_smooth :
    ContDiffOn ℝ 3 triangleArea {s : Fin 3→ℝ | 0<gramDet s} := by
  have a (i : Fin 3) : ContDiff ℝ 3 (fun q : Fin 3→ℝ=>q i) :=
    contDiff_apply ℝ (fun _ : Fin 3=>ℝ) i
  have H : ContDiff ℝ 3 gramDet :=
    ((a 0).mul (a 1)).sub ((((a 0).add (a 1)).sub (a 2)).div_const 2 |>.pow 2)
  intro p hp
  exact ((H.contDiffAt.sqrt (show gramDet p≠0 from (show 0<gramDet p from hp).ne')).div_const 2).contDiffWithinAt

private theorem s08_triangle_positive_open :
    IsOpen {s : Fin 3→ℝ | 0<gramDet s} := by
  have a (i : Fin 3) : Continuous (fun q : Fin 3→ℝ=>q i) := continuous_apply i
  have G : Continuous gramDet :=
    ((a 0).mul (a 1)).sub ((((a 0).add (a 1)).sub (a 2)).div_const 2 |>.pow 2)
  exact isOpen_lt continuous_const G


variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

def physicalTriple (U : UniformChart (ℝ×(P×ℝ)) Coord)
    (z : (ℝ × (Fin 3 → P)) × ℝ) : Fin 3 → ℝ :=
  fun i => U.normalizedEnergy (z.1.1,(z.1.2 i,z.2))

theorem physicalTriple_smooth (U : UniformChart (ℝ×(P×ℝ)) Coord)
    (h : ContDiff ℝ 5 U.normalizedEnergy) :
    ContDiff ℝ 3 (physicalTriple U) := by
  apply contDiff_pi.mpr
  intro i
  have I : ContDiff ℝ 3 (fun z : (ℝ × (Fin 3 → P)) × ℝ => z.1.2 i) :=
    (contDiff_apply ℝ (fun _ : Fin 3 => P) i).comp (contDiff_snd.comp contDiff_fst)
  exact (h.of_le (by decide : (3:ℕ∞ω)≤5)).comp
    ((contDiff_fst.comp contDiff_fst).prodMk (I.prodMk contDiff_snd))

theorem fine_area_C3_and_jets
    (U : UniformChart (ℝ×(P×ℝ)) Coord) (G : PhysicalGeodesicHistory R)
    (smooth : ContDiff ℝ 5 U.normalizedEnergy)
    (marks : ∀ n,H n → Fin 3 → P) (K : Set (Fin 3 → P)) (hK : IsCompact K)
    (inK : ∀ n h, marks n h∈K)
    (A T₀ r : ℝ) (hA : 0<A) (time : r<T₀)
    (strict : ∀ a∈Icc (-A) A,∀ q∈K,∀ t∈Icc (-T₀) T₀,
      0<gramDet (physicalTriple U ((a,q),t)))
    (readback : ∀ n h,(R.registry n).localHingeScale h≤A→∀ t∈Ioo (-T₀) T₀,
      G.hingeNormalizedSides n h t =
        physicalTriple U (((R.registry n).localHingeScale h, marks n h),t)) :
    ∃ B≥0, ∀ n h,(R.registry n).localHingeScale h≤A→∀ t,|t|≤r→
      ContDiffAt ℝ 3 (G.hingeArea n h) t ∧ ∀ j≤(3:ℕ),
      |iteratedDeriv j (G.hingeArea n h) t|≤B*((R.registry n).localHingeScale h)^2 := by
  let S := physicalTriple U
  have S3 : ContDiff ℝ 3 S := physicalTriple_smooth U smooth
  let Z := Icc (-A) A ×ˢ K
  have cZ : IsCompact Z := isCompact_Icc.prod hK
  have c := (cZ.prod (isCompact_Icc (a:=-T₀) (b:=T₀))).image S3.continuous
  have sub : S '' (Z ×ˢ Icc (-T₀) T₀)⊆{s : Fin 3→ℝ | 0<gramDet s} := by
    rintro _ ⟨⟨⟨a,q⟩,t⟩,⟨⟨ha,hq⟩,ht⟩,rfl⟩
    exact strict a ha q hq t ht
  obtain ⟨V,_,hV,area,aS,aEq⟩ := common_compact_strict_extension triangleArea _
    _ s08_triangle_positive_open c sub 3 s08_triangleArea_open_smooth
  obtain ⟨B,hB,J⟩ := uniform_compact_real_time_jets (area ∘ S) Z cZ T₀ (aS.comp S3)
  refine ⟨B,hB,?_⟩
  intro n h ha t ht
  let a := (R.registry n).localHingeScale h
  let p := (a,marks n h)
  have hp : p∈Z :=
    ⟨⟨(neg_nonpos.mpr hA.le).trans ((R.registry n).localHingeScale_pos h).le,ha⟩,inK n h⟩
  have htO : t∈Ioo (-T₀) T₀ := abs_lt.mp (ht.trans_lt time)
  have E : G.hingeNormalizedArea n h=ᶠ[𝓝 t] (fun u=>area (S (p,u))) := by
    filter_upwards [isOpen_Ioo.mem_nhds htO] with u hu
    have ZU : (p,u)∈Z ×ˢ Icc (-T₀) T₀ := ⟨hp,Ioo_subset_Icc_self hu⟩
    unfold PhysicalGeodesicHistory.hingeNormalizedArea
    rw [readback n h ha u hu]
    exact (aEq (hV (mem_image_of_mem S ZU))).symm
  constructor
  · have S₀ : ContDiff ℝ 3 (fun u : ℝ => area (S (p,u))) :=
      (aS.comp S3).comp (contDiff_const.prodMk contDiff_id)
    have S₁ : ContDiffAt ℝ 3 (G.hingeNormalizedArea n h) t :=
      S₀.contDiffAt.congr_of_eventuallyEq E
    rw [show G.hingeArea n h=(fun u => a^2*G.hingeNormalizedArea n h u)
      from funext (G.hingeArea_eq_scale n h)]
    exact contDiffAt_const.mul S₁
  · intro j hj
    apply G.hingeArea_jet_of_normalized n h t B j
    rw [E.iteratedDeriv_eq]
    exact J p hp t (Ioo_subset_Icc_self htO) j hj

#print axioms zero_scale_open_strip
#print axioms fine_area_C3_and_jets
end
end SAQG.Sections.Gravity.ReggeInterpolation
