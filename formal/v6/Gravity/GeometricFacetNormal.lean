import Gravity.PhysicalDevelopedPlane

/-! A facet's future normal is forced by its embedded tetrahedron. Project
the fixed future timelike background vector off the actual spacelike
tangent space with its induced Gram, then normalize. No selected normal
coefficients enter the construction. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes Matrix
open scoped BigOperators
noncomputable section

def SpacelikeAffineFacet.timeCovector (F : SpacelikeAffineFacet) : Ref 3 :=
  fun i => flatPair tilt (F.tangent (refAxis i))

def SpacelikeAffineFacet.timeProjection (F : SpacelikeAffineFacet) : Ref 3 :=
  F.gram.det⁻¹ • F.gram.cramer F.timeCovector

def SpacelikeAffineFacet.timeResidual (F : SpacelikeAffineFacet) : Coord :=
  tilt-F.tangent F.timeProjection

theorem SpacelikeAffineFacet.time_projection_pair (F : SpacelikeAffineFacet) (u : Ref 3) :
    flatPair (F.tangent F.timeProjection) (F.tangent u)=flatPair tilt (F.tangent u) := by
  have hp : F.gram *ᵥ F.timeProjection=F.timeCovector := by
    have hn : F.gram.det≠0 := F.gramDetPos.ne'
    unfold SpacelikeAffineFacet.timeProjection
    rw [Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,inv_mul_cancel₀ hn,one_smul]
  rw [flatPair_comm,flatPair_apply,F.tangent_pair,hp]
  conv_rhs => rw [←refAxis_sum u]
  simp [SpacelikeAffineFacet.timeCovector,map_sum,map_smul,smul_eq_mul]

theorem SpacelikeAffineFacet.residual_perp (F : SpacelikeAffineFacet) (u : Ref 3) :
    flatPair F.timeResidual (F.tangent u)=0 := by
  simp only [SpacelikeAffineFacet.timeResidual,map_sub,LinearMap.sub_apply,
    F.time_projection_pair,sub_self]

theorem flatPair_tilt (x : Coord) : flatPair tilt x= -(1/1000:ℝ)*d4 x tilt := by
  have ht : d4 tilt tilt=85 := by norm_num [d4,tilt]
  change d4 tilt x-(1001/85000:ℝ)*d4 tilt tilt*d4 x tilt=_
  rw [ht,d4_comm tilt x]
  ring

theorem SpacelikeAffineFacet.residual_is_timelike (F : SpacelikeAffineFacet) :
    flatPair F.timeResidual F.timeResidual<0 := by
  let z := F.tangent F.timeProjection
  have hz : 0≤flatPair z z := by
    by_cases h : F.timeProjection=0
    · simp [z,h,←flatPair_apply]
    · exact (F.spacelike F.timeProjection h).le
  have ht : flatPair tilt tilt<0 := by
    rw [flatPair_tilt]
    norm_num [d4,tilt]
  have h0 := F.residual_perp F.timeProjection
  change flatPair (tilt-z) z=0 at h0
  rw [map_sub,LinearMap.sub_apply] at h0
  change flatPair (tilt-z) (tilt-z)<0
  simp only [map_sub,LinearMap.sub_apply]
  rw [flatPair_comm z tilt]
  linarith

theorem SpacelikeAffineFacet.residual_is_future (F : SpacelikeAffineFacet) :
    0<d4 F.timeResidual tilt := by
  have h := F.residual_is_timelike
  have he : flatPair F.timeResidual F.timeResidual=flatPair tilt F.timeResidual := by
    have h0 := F.residual_perp F.timeProjection
    rw [flatPair_comm] at h0
    change flatPair (tilt-F.tangent F.timeProjection) F.timeResidual=flatPair tilt F.timeResidual
    rw [map_sub,LinearMap.sub_apply,h0,sub_zero]
  rw [he,flatPair_tilt] at h
  linarith

def SpacelikeAffineFacet.computedNormal (F : SpacelikeAffineFacet) : Coord :=
  (Real.sqrt (-flatPair F.timeResidual F.timeResidual))⁻¹ • F.timeResidual

theorem SpacelikeAffineFacet.computedNormal_unit (F : SpacelikeAffineFacet) :
    flatPair F.computedNormal F.computedNormal= -1 := by
  have he : 0< -flatPair F.timeResidual F.timeResidual := neg_pos.mpr F.residual_is_timelike
  have hs := Real.sq_sqrt he.le
  have hsn := (Real.sqrt_pos.mpr he).ne'
  unfold SpacelikeAffineFacet.computedNormal
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  field_simp
  linarith

theorem SpacelikeAffineFacet.computedNormal_future (F : SpacelikeAffineFacet) :
    0<d4 F.computedNormal tilt := by
  let c := (Real.sqrt (-flatPair F.timeResidual F.timeResidual))⁻¹
  have hc : 0<c := inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr F.residual_is_timelike))
  change 0<d4 (c • F.timeResidual) tilt
  have he : d4 (c • F.timeResidual) tilt=c*d4 F.timeResidual tilt := by
    unfold d4
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact mul_pos hc F.residual_is_future

theorem SpacelikeAffineFacet.computedNormal_perp (F : SpacelikeAffineFacet) (u : Ref 3) :
    flatPair F.computedNormal (F.tangent u)=0 := by
  simp only [SpacelikeAffineFacet.computedNormal,map_smul,LinearMap.smul_apply,
    F.residual_perp,smul_zero]

theorem SpacelikeAffineFacet.normal_unique (F : SpacelikeAffineFacet) (n : Coord)
    (hn : flatPair n n= -1) (hf : 0<d4 n tilt) (horth : ∀ u, flatPair n (F.tangent u)=0) :
    n=F.computedNormal := by
  obtain ⟨t,u,he⟩ := normal_tetrahedron_span F F.computedNormal
    F.computedNormal_unit F.computedNormal_perp n
  have hz := horth u
  rw [he,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    F.computedNormal_perp,smul_zero,zero_add] at hz
  have hz' : u=0 := by
    by_contra h
    have hp := F.spacelike u h
    have hnz : 0 < flatPair (F.tangent u) (F.tangent u) := hp
    rw [hz] at hnz
    exact (lt_irrefl 0) hnz
  simp only [hz',map_zero,add_zero] at he
  have hmag := hn
  simp only [he,map_smul,LinearMap.smul_apply,smul_eq_mul,F.computedNormal_unit] at hmag
  have ht : t*t=1 := by nlinarith
  have hpos : 0<t := by
    have hh : d4 (t • F.computedNormal) tilt=t*d4 F.computedNormal tilt := by
      unfold d4
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    rw [he,hh] at hf
    exact pos_of_mul_pos_left hf F.computedNormal_future.le
  have ht1 : t=1 := (mul_self_inj_of_nonneg hpos.le zero_le_one).mp (by simpa using ht)
  simpa [ht1] using he

theorem AdjacentSpacelikeFacet.normal_from_edge_gram (A : AdjacentSpacelikeFacet) :
    A.normal=A.facet.computedNormal :=
  A.facet.normal_unique A.normal A.normalUnit A.normalFuture A.normalFacet

end
end SAQG.Sections.Gravity.ReggeInterpolation
