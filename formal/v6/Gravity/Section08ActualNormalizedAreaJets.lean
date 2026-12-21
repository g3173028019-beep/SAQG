import Gravity.Section08CompactActualTimeJets

/-! Uniform third normalized area jets of the original registered
hinge. They come from the same three actual BVP energies, their exact
scale factors, and one compact strictly spacelike normalized Gram
class, not from postulated area derivatives. -/
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2200000

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

def commonActualAreaSides (U : Fin 3→UniformChart (P×ℝ) Coord)
    (ratio : Fin 3→P×ℝ→ℝ) (p : P×ℝ) : Fin 3→ℝ :=
  fun i=>(ratio i p)^2*(U i).normalizedEnergy p

private theorem normalized_triangleArea_open_smooth :
    ContDiffOn ℝ 3 triangleArea {s : Fin 3→ℝ | 0<gramDet s} := by
  have a (i : Fin 3) : ContDiff ℝ 3 (fun q : Fin 3→ℝ=>q i) :=
    contDiff_apply ℝ (fun _ : Fin 3=>ℝ) i
  have H : ContDiff ℝ 3 gramDet :=
    ((a 0).mul (a 1)).sub ((((a 0).add (a 1)).sub (a 2)).div_const 2 |>.pow 2)
  intro p hp
  exact ((H.contDiffAt.sqrt (show gramDet p≠0 from (show 0<gramDet p from hp).ne')).div_const 2).contDiffWithinAt

private theorem normalized_triangle_positive_open :
    IsOpen {s : Fin 3→ℝ | 0<gramDet s} := by
  have a (i : Fin 3) : Continuous (fun q : Fin 3→ℝ=>q i) := continuous_apply i
  have G : Continuous gramDet :=
    ((a 0).mul (a 1)).sub ((((a 0).add (a 1)).sub (a 2)).div_const 2 |>.pow 2)
  exact isOpen_lt continuous_const G

theorem original_actual_common_three_side_normalized_area_jets
    (G : PhysicalGeodesicHistory R)
    (U : Fin 3→UniformChart (P×ℝ) Coord)
    (q : ∀ n,H n→P) (ratio : Fin 3→P×ℝ→ℝ)
    (K : Set P) (hK : IsCompact K) (T₀ : ℝ)
    (controls : ∀ n h,q n h∈K)
    (ratioSmooth : ∀ i,ContDiff ℝ 3 (ratio i))
    (scale : ∀ i,ContDiff ℝ 3 (U i).scale)
    (origin : ∀ i,ContDiff ℝ 3 (U i).origin)
    (dir : ∀ i,ContDiff ℝ 3 (U i).direction)
    (hΓ : ∀ i,ContDiff ℝ 3 (U i).Γ) (hg : ∀ i,ContDiff ℝ 3 (U i).g)
    (physicalScale : ∀ n h t i,(U i).scale (q n h,t)=
      (R.registry n).localHingeScale h*ratio i (q n h,t))
    (physicalEnergy : ∀ n h t i,(U i).physicalEnergy (q n h,t)=G.hingeSquaredSides n h t i)
    (strict : ∀ p∈K,∀ t∈Icc (-T₀) T₀,0<gramDet (commonActualAreaSides U ratio (p,t))) :
    ∃ A≥0,∀ n h t,|t|≤T₀→∀ j≤(3:ℕ),
      |iteratedDeriv j (G.hingeNormalizedArea n h) t|≤A := by
  let sides := commonActualAreaSides U ratio
  have smooth : ContDiff ℝ 3 sides := contDiff_pi.2 (fun i=>
    ((ratioSmooth i).pow 2).mul ((U i).normalizedEnergy_C3 (scale i) (origin i) (dir i) (hΓ i) (hg i)))
  let Z := K ×ˢ Icc (-T₀) T₀
  have hz : IsCompact Z := hK.prod isCompact_Icc
  have hs : IsCompact (sides '' Z) := hz.image smooth.continuous
  have sub : sides '' Z⊆{s : Fin 3→ℝ | 0<gramDet s} := by
    rintro _ ⟨⟨p,t⟩,⟨hp,ht⟩,rfl⟩
    exact strict p hp t ht
  obtain ⟨V,oV,hV,area,aS,aEq⟩ := common_compact_strict_extension triangleArea _
    (sides '' Z) normalized_triangle_positive_open hs sub 3 normalized_triangleArea_open_smooth
  have J := uniform_compact_real_time_jets (area ∘ sides) K hK T₀ (aS.comp smooth)
  obtain ⟨A,hA,HA⟩ := J
  have read (n : ℕ) (h : H n) (t : ℝ) :
      G.hingeNormalizedSides n h t=sides (q n h,t) := by
    let a := (R.registry n).localHingeScale h
    have na : a≠0 := ((R.registry n).localHingeScale_pos h).ne'
    funext i
    change (a^2)⁻¹*G.hingeSquaredSides n h t i=(ratio i (q n h,t))^2*(U i).normalizedEnergy (q n h,t)
    rw [←physicalEnergy n h t i,(U i).physicalEnergy_eq_scaled,physicalScale n h t i,mul_pow,
      ←mul_assoc,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ na),one_mul]
  refine ⟨A,hA,?_⟩
  intro n h t ht j hj
  have tI : t∈Icc (-T₀) T₀ := abs_le.mp ht
  have v : sides (q n h,t)∈V := hV (mem_image_of_mem _ (show (q n h,t)∈Z from ⟨controls n h,tI⟩))
  have E : G.hingeNormalizedArea n h=ᶠ[𝓝 t] (fun s=>area (sides (q n h,s))) := by
    have C : Continuous (fun s=>sides (q n h,s)) :=
      smooth.continuous.comp (continuous_const.prodMk continuous_id)
    filter_upwards [C.continuousAt.preimage_mem_nhds (oV.mem_nhds v)] with s hs
    unfold PhysicalGeodesicHistory.hingeNormalizedArea
    rw [read]
    exact (aEq hs).symm
  rw [E.iteratedDeriv_eq]
  exact HA (q n h) (controls n h) t tI j hj

#print axioms original_actual_common_three_side_normalized_area_jets
end
end SAQG.Sections.Gravity.ReggeInterpolation
