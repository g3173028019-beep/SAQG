import Gravity.PhysicalHingeRegistration
import Gravity.DevelopedGauge

/-! The common developed normal plane is constructed from an actual
incident proper tetrahedron/triangle and a future normal. Matching physical
hinge vertices transports normal-plane membership; no numerical
rapidity-matching hypothesis is part of the construction. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes SAQG.Gravity
open scoped BigOperators ContDiff
noncomputable section

def flatPairRight (u : Coord) : Coord →ₗ[ℝ] ℝ where
  toFun v := lorentz u v
  map_add' v w := by unfold lorentz d4; simp only [Pi.add_apply]; ring
  map_smul' a v := by
    unfold lorentz d4
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

def flatPair : LinearMap.BilinForm ℝ Coord where
  toFun := flatPairRight
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change lorentz (u+v) w=lorentz u w+lorentz v w
    unfold lorentz d4
    simp only [Pi.add_apply]
    ring
  map_smul' a u := by
    apply LinearMap.ext
    intro w
    change lorentz (a • u) w=a*lorentz u w
    unfold lorentz d4
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

@[simp] theorem flatPair_apply (u v : Coord) : flatPair u v=lorentz u v := rfl

theorem flatPair_comm (u v : Coord) : flatPair u v=flatPair v u := by
  change lorentz u v=lorentz v u
  unfold lorentz d4
  ring

def AdjacentSpacelikeFacet.lowerChart (A : AdjacentSpacelikeFacet) : TriangleLabel → SpacelikeAffineFacet
  | none => A.facet.relabel (capSwap 0)
  | some _ => A.facet

def lowerLabel : TriangleLabel → Fin 3
  | none => 0
  | some k => k

theorem AdjacentSpacelikeFacet.triangle_is_lower (A : AdjacentSpacelikeFacet) (i : TriangleLabel) :
    A.facet.triangleProperParam i=(A.lowerChart i).lowerProperParam (lowerLabel i) := by
  cases i <;> rfl

theorem AdjacentSpacelikeFacet.conormal_is_lower (A : AdjacentSpacelikeFacet) (i : TriangleLabel) :
    A.facet.triangleConormal i=(A.lowerChart i).outwardLower (lowerLabel i) := by
  cases i <;> rfl

theorem AdjacentSpacelikeFacet.normal_in_lower_chart (A : AdjacentSpacelikeFacet)
    (i : TriangleLabel) (u : Ref 3) : flatPair A.normal ((A.lowerChart i).tangent u)=0 := by
  cases i with
  | none => exact A.normalFacet (rebaseLinear (capSwap 0) u)
  | some k => exact A.normalFacet u

theorem AdjacentSpacelikeFacet.normal_triangle (A : AdjacentSpacelikeFacet) (i : TriangleLabel)
    (u : Ref 2) : flatPair A.normal ((A.facet.triangleProperParam i).tangent u)=0 := by
  rw [A.triangle_is_lower]
  exact A.normal_in_lower_chart i _

theorem AdjacentSpacelikeFacet.conormal_triangle (A : AdjacentSpacelikeFacet)
    (i : TriangleLabel) (u : Ref 2) :
    flatPair (A.facet.triangleConormal i) ((A.facet.triangleProperParam i).tangent u)=0 := by
  rw [A.conormal_is_lower,A.triangle_is_lower,flatPair_comm]
  change flatPair ((A.lowerChart i).tangent ((lowerLabel i).insertNth 0 u))
    ((A.lowerChart i).outwardLower (lowerLabel i))=0
  exact (A.lowerChart i).outwardLower_orthogonal _ _ (by simp)

theorem AdjacentSpacelikeFacet.normal_conormal (A : AdjacentSpacelikeFacet)
    (i : TriangleLabel) : flatPair A.normal (A.facet.triangleConormal i)=0 := by
  rw [A.conormal_is_lower,SpacelikeAffineFacet.outwardLower,map_smul,
    A.normal_in_lower_chart,smul_zero]

theorem AdjacentSpacelikeFacet.conormal_unit (A : AdjacentSpacelikeFacet) (i : TriangleLabel) :
    flatPair (A.facet.triangleConormal i) (A.facet.triangleConormal i)=1 := by
  rw [A.conormal_is_lower,flatPair_apply]
  exact (A.lowerChart i).outwardLower_unit _

theorem normal_tetrahedron_span (F : SpacelikeAffineFacet) (n : Coord)
    (hn : flatPair n n= -1) (nh : ∀ u, flatPair n (F.tangent u)=0) (x : Coord) :
    ∃ t : ℝ, ∃ u : Ref 3, x=t • n+F.tangent u := by
  let L : (ℝ×Ref 3) →ₗ[ℝ] Coord :=
    (LinearMap.id.smulRight n).coprod F.tangent.toLinearMap
  have happ (u : ℝ×Ref 3) : L u=u.1 • n+F.tangent u.2 := rfl
  have hker (u : ℝ×Ref 3) (hu : L u=0) : u=0 := by
    have he := congrArg (flatPair n) hu
    rw [happ,map_add,map_smul,hn,nh,map_zero,add_zero,smul_eq_mul,mul_neg_one] at he
    have ht : u.1=0 := neg_eq_zero.mp he
    have hT : F.tangent u.2=0 := by simpa [happ,ht] using hu
    have hU : u.2=0 := by
      by_contra hu2
      have hs := F.spacelike u.2 hu2
      rw [hT,←flatPair_apply,map_zero] at hs
      exact (lt_irrefl 0) hs
    exact Prod.ext ht hU
  have hi : Function.Injective L := by
    intro u v h
    have hs : L (u-v)=0 := by rw [map_sub,h,sub_self]
    exact sub_eq_zero.mp (hker (u-v) hs)
  have hd : Module.finrank ℝ (ℝ×Ref 3)=Module.finrank ℝ Coord := by
    simp [Ref,Coord,Module.finrank_prod ]
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi x
  exact ⟨y.1,y.2,hy.symm.trans (happ y)⟩

theorem AdjacentSpacelikeFacet.normal_triangle_complete (A : AdjacentSpacelikeFacet)
    (i : TriangleLabel) (x : Coord) (hn : flatPair A.normal x=0)
    (hm : flatPair (A.facet.triangleConormal i) x=0)
    (ht : ∀ u, flatPair x ((A.facet.triangleProperParam i).tangent u)=0) : x=0 := by
  obtain ⟨t,u,hx⟩ := normal_tetrahedron_span (A.lowerChart i) A.normal
    A.normalUnit (A.normal_in_lower_chart i) x
  have h0 := hn
  have hnn : flatPair A.normal A.normal= -1 := A.normalUnit
  rw [hx,map_add,map_smul,hnn,A.normal_in_lower_chart,add_zero,smul_eq_mul,mul_neg_one] at h0
  have ht0 : t=0 := neg_eq_zero.mp h0
  simp only [ht0,zero_smul,zero_add] at hx
  have hflux := (A.lowerChart i).lower_conormal_flux (lowerLabel i) u
  have hm0 := hm
  rw [A.conormal_is_lower,flatPair_comm,flatPair_apply,hx] at hm0
  rw [hm0,zero_mul] at hflux
  have huk : u (lowerLabel i)=0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp hflux.symm)).resolve_left (A.lowerChart i).density_pos.ne'
  have hu : (lowerLabel i).insertNth 0 ((lowerLabel i).removeNth u)=u := by
    simpa only [huk] using Fin.insertNth_self_removeNth (lowerLabel i) u
  have he : (A.facet.triangleProperParam i).tangent ((lowerLabel i).removeNth u)=x := by
    rw [A.triangle_is_lower]
    change (A.lowerChart i).tangent ((lowerLabel i).insertNth 0 ((lowerLabel i).removeNth u))=x
    rw [hu,←hx]
  have hsq := ht ((lowerLabel i).removeNth u)
  rw [he] at hsq
  by_contra hnz
  have hun : u≠0 := fun h => hnz (by rw [hx,h,map_zero])
  have hp := (A.lowerChart i).spacelike u hun
  rw [←hx,←flatPair_apply,hsq] at hp
  exact (lt_irrefl 0) hp

theorem properPlane_match (P Q : ProperParam 2)
    (σ : Equiv.Perm (Option (Fin 2))) (hv : ∀ j, Q.vertex j=P.vertex (σ j)) (v : Coord) :
    (∀ u, flatPair v (P.tangent u)=0) ↔ (∀ u, flatPair v (Q.tangent u)=0) := by
  have hf := P.same_vertices_rebased Q σ hv
  constructor
  · intro h u
    have hd := h (rebaseLinear σ.symm u)
    rw [←hf] at hd
    change flatPair v (Q.tangent (rebaseLinear σ (rebaseLinear σ.symm u)))=0 at hd
    have hi : rebaseLinear σ (rebaseLinear σ.symm u)=u := by
      simpa only [Equiv.symm_symm] using rebaseLinear_inverse σ.symm u
    rwa [hi] at hd
  · intro h u
    rw [←hf]
    exact h (rebaseLinear σ u)

end
end SAQG.Sections.Gravity.ReggeInterpolation
