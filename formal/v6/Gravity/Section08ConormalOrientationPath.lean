import Gravity.Section08NormalOrientationPath
import Gravity.SignedGramAngle
import Mathlib.Topology.Instances.Matrix

/-! The actual computed side and signed boost ray are transported on the
same registered spacelike facet path, without selecting a sign label in
advance. At the end, an actual discrete star separately supplies the
nonzero wedge determinant. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes SAQG.Gravity
open scoped Topology Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000

theorem actual_computed_normal_uniformOn_compact {P : Type} [UniformSpace P]
    (F : P→SpacelikeAffineFacet) {s : Set P} (hK : IsCompact s)
    (ht : ContinuousOn (fun t=>(F t).tangent) s) :
    UniformContinuousOn (fun t=>(F t).computedNormal) s :=
  hK.uniformContinuousOn_of_continuous (actual_computed_spacelike_normal_continuousOn F ht)

theorem actual_spacelike_lower_conormal_continuousOn {P : Type} [TopologicalSpace P]
    (F : P→SpacelikeAffineFacet) {s : Set P}
    (ht : ContinuousOn (fun t=>(F t).tangent) s) (j : Fin 3) :
    ContinuousOn (fun t=>(F t).outwardLower j) s := by
  have entry (i k : Fin 3) : ContinuousOn (fun t=>(F t).gram i k) s :=
    actual_flat_pair_continuousOn (ht.clm_apply continuous_const.continuousOn)
      (ht.clm_apply continuous_const.continuousOn)
  have hG : Continuous (fun t : s => (F t).gram) := by
    apply continuous_matrix
    intro i k
    exact continuousOn_iff_continuous_domRestrict.mp (entry i k)
  have hC : ContinuousOn (fun t=>(F t).cofactor j) s :=
    continuousOn_iff_continuous_domRestrict.mpr (hG.matrix_cramer continuous_const)
  have hD : ContinuousOn (fun t=>(F t).gram.det) s :=
    continuousOn_iff_continuous_domRestrict.mpr hG.matrix_det
  have hD₂ : ContinuousOn (fun t=>((F t).lowerGram j).det) s :=
    continuousOn_iff_continuous_domRestrict.mpr ((hG.matrix_submatrix _ _).matrix_det)
  have hRoot := Real.continuous_sqrt.comp_continuousOn (hD.mul hD₂)
  have hR : ContinuousOn
      (fun t=>-(Real.sqrt ((F t).gram.det*((F t).lowerGram j).det))⁻¹) s :=
    (hRoot.inv₀ (fun t _=>
      (Real.sqrt_pos.mpr (mul_pos (F t).gramDetPos ((F t).lowerGram_pos j))).ne')).neg
  exact hR.smul (ht.clm_apply hC)

theorem actual_spacelike_triangle_conormal_continuousOn {P : Type} [TopologicalSpace P]
    (F : P→SpacelikeAffineFacet) {s : Set P}
    (ht : ContinuousOn (fun t=>(F t).tangent) s) (j : TriangleLabel) :
    ContinuousOn (fun t=>(F t).triangleConormal j) s := by
  cases j with
  | none =>
    have HR : ContinuousOn (fun t=>((F t).relabel (capSwap 0)).tangent) s :=
      ht.clm_comp continuous_const.continuousOn
    exact actual_spacelike_lower_conormal_continuousOn (fun t=>(F t).relabel (capSwap 0)) HR 0
  | some k => exact actual_spacelike_lower_conormal_continuousOn F ht k

theorem actual_incidence_axis_sign_stays
    (A₀ : ℝ→AdjacentSpacelikeFacet) (k₀ : TriangleLabel)
    (X : ∀ t : ℝ,PlaneIncidence (PhysicalNormalPlane.ofIncidence (A₀ t) k₀))
    (k : TriangleLabel) (hLabel : ∀ t∈Icc (0:ℝ) 1,(X t).i=k)
    (rootTang : ContinuousOn (fun t=>(A₀ t).facet.tangent) (Icc (0:ℝ) 1))
    (faceTang : ContinuousOn (fun t=>(X t).A.facet.tangent) (Icc (0:ℝ) 1))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    (X t).side=(X 0).side := by
  let f := fun t=>flatPair ((A₀ t).facet.triangleConormal k₀) ((X t).A.facet.triangleConormal k)
  have cf : ContinuousOn f (Icc (0:ℝ) 1) :=
    actual_flat_pair_continuousOn
      (actual_spacelike_triangle_conormal_continuousOn (fun u=>(A₀ u).facet) rootTang k₀)
      (actual_spacelike_triangle_conormal_continuousOn (fun u=>(X u).A.facet) faceTang k)
  have E (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      ((PhysicalNormalPlane.ofIncidence (A₀ u) k₀).coordinate (X u).conormal).axis=f u := by
    change flatPair ((A₀ u).facet.triangleConormal k₀) ((X u).A.facet.triangleConormal (X u).i)=_
    rw [hLabel u hu]
  have N (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : f u≠0 := by
    rw [←E u hu]
    exact (X u).conormal_axis_ne_zero
  have hs := (actual_strict_real_path_sign f cf N ht).1
  have h0 : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  unfold PlaneIncidence.side
  rw [E t ht,E 0 h0]
  by_cases z : 0<f 0
  · rw [ite_eq_left z,ite_eq_left (hs.mpr z)]
  · rw [ite_eq_right z,ite_eq_right (fun h=>z (hs.mp h))]

theorem actual_incidence_ray_coordinates_continuousOn
    (A₀ : ℝ→AdjacentSpacelikeFacet) (k₀ : TriangleLabel)
    (X : ∀ t : ℝ,PlaneIncidence (PhysicalNormalPlane.ofIncidence (A₀ t) k₀))
    (k : TriangleLabel) (hLabel : ∀ t∈Icc (0:ℝ) 1,(X t).i=k)
    (rootTang : ContinuousOn (fun t=>(A₀ t).facet.tangent) (Icc (0:ℝ) 1))
    (faceTang : ContinuousOn (fun t=>(X t).A.facet.tangent) (Icc (0:ℝ) 1)) :
    ContinuousOn (fun t=>(X t).ray.time) (Icc (0:ℝ) 1) ∧
      ContinuousOn (fun t=>(X t).ray.axis) (Icc (0:ℝ) 1) := by
  let F := fun u=>(A₀ u).facet
  let G := fun u=>(X u).A.facet
  let a := fun u=>adaptedTriangleAxis (X 0).side ((G u).triangleConormal k)
  have hc := actual_spacelike_triangle_conormal_continuousOn G faceTang k
  have ha : ContinuousOn a (Icc (0:ℝ) 1) := by
    cases h : (X 0).side with
    | left => simpa [a,adaptedTriangleAxis,h] using hc
    | right => simpa [a,adaptedTriangleAxis,h] using hc.neg
  have J (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : (X u).axis=a u := by
    unfold PlaneIncidence.axis PlaneIncidence.conormal a G
    rw [hLabel u hu,actual_incidence_axis_sign_stays A₀ k₀ X k hLabel rootTang faceTang hu]
  have hn := actual_computed_spacelike_normal_continuousOn F rootTang
  have hM := actual_spacelike_triangle_conormal_continuousOn F rootTang k₀
  refine ⟨?_,?_⟩
  · apply ((actual_flat_pair_continuousOn hn ha).neg).congr
    intro u hu
    change -flatPair (A₀ u).normal (X u).axis=-flatPair (F u).computedNormal (a u)
    rw [AdjacentSpacelikeFacet.normal_from_edge_gram,J u hu]
  · apply (actual_flat_pair_continuousOn hM ha).congr
    intro u hu
    change flatPair ((F u).triangleConormal k₀) (X u).axis=
      flatPair ((F u).triangleConormal k₀) (a u)
    rw [J u hu]

theorem actual_oriented_ray_wedge_sign_persists (u v : ℝ→NVec ℝ)
    (ut : ContinuousOn (fun t=>(u t).time) (Icc (0:ℝ) 1))
    (ua : ContinuousOn (fun t=>(u t).axis) (Icc (0:ℝ) 1))
    (vt : ContinuousOn (fun t=>(v t).time) (Icc (0:ℝ) 1))
    (va : ContinuousOn (fun t=>(v t).axis) (Icc (0:ℝ) 1))
    (strict : ∀ t∈Icc (0:ℝ) 1,SignedGramAngle.orientedArea (u t) (v t)≠0)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let A := fun x=>SignedGramAngle.orientedArea (u x) (v x)
    (0<A t ↔ 0<A 0) ∧ (A t<0 ↔ A 0<0) :=
  actual_strict_real_path_sign _ ((ua.mul vt).sub (ut.mul va)) strict ht

#print axioms actual_computed_normal_uniformOn_compact
#print axioms actual_spacelike_lower_conormal_continuousOn
#print axioms actual_spacelike_triangle_conormal_continuousOn
#print axioms actual_incidence_axis_sign_stays
#print axioms actual_incidence_ray_coordinates_continuousOn
#print axioms actual_oriented_ray_wedge_sign_persists
end
end SAQG.Sections.Gravity.ReggeInterpolation
