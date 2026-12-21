import Gravity.ReggeChain

/-! Algebra behind the actual tetrahedron in §8.2 and edge interpolation in
§8.5.1. These are precursor geometric facts, not a claim that the Lorentzian
holonomy jump, uniform stars, or convergent mesh transport are formalized. -/
namespace SAQG.Sections.Gravity
open Lean.Grind SAQG.Gravity

structure V3 (K : Type) where
  x : K
  y : K
  z : K

section Vec
variable {K : Type} [CommRing K]
def dot (u v : V3 K) := u.x*v.x+u.y*v.y+u.z*v.z
def cross (u v : V3 K) : V3 K :=
  ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩
def vsub (u v : V3 K) : V3 K := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩

def orientedTetFaces (u v w : V3 K) : Four (V3 K) :=
   ⟨cross (vsub w u) (vsub v u), cross v w, cross w u, cross u v⟩

/-- For an oriented tetrahedron with vertices (0,u,v,w), twice the oriented
face areas are explicit cross products and satisfy geometric closure. Either
orientation gives closure; changing the ambient orientation flips all four.
The model must choose the outward orientation when matching the branch. -/
theorem tet_area_closure (u v w : V3 K) :
    let f := orientedTetFaces u v w
    f.a.x+f.b.x+f.c.x+f.d.x=0 ∧
    f.a.y+f.b.y+f.c.y+f.d.y=0 ∧
    f.a.z+f.b.z+f.c.z+f.d.z=0 := by
  dsimp [orientedTetFaces,vsub,cross]
  constructor
  · grind
  · constructor <;> grind

/-- Signed area normal basis is independent if the oriented triple product is
a unit. This checks geometric rank directly from the actual vertices. -/
theorem dual_face_rank (u v w x : V3 K) (a b c invDet : K)
    (det : dot u (cross v w)*invDet=1)
    (hx : x.x=a*(cross v w).x+b*(cross w u).x+c*(cross u v).x)
    (hy : x.y=a*(cross v w).y+b*(cross w u).y+c*(cross u v).y)
    (hz : x.z=a*(cross v w).z+b*(cross w u).z+c*(cross u v).z)
    (zero : x.x=0 ∧ x.y=0 ∧ x.z=0) : a=0 ∧ b=0 ∧ c=0 := by
  have A : dot u x=a*dot u (cross v w) := by
    dsimp [dot,cross] at *; grind
  have B : dot v x=b*dot u (cross v w) := by
    dsimp [dot,cross] at *; grind
  have C : dot w x=c*dot u (cross v w) := by
    dsimp [dot,cross] at *; grind
  have a0 : dot u x=0 := by unfold dot; grind
  have b0 : dot v x=0 := by unfold dot; grind
  have c0 : dot w x=0 := by unfold dot; grind
  exact ⟨by grind, by grind, by grind⟩
end Vec

section Polarization
variable {K : Type} [CommRing K] {I : Type} [DecidableEq I]
def interpEdgeForm (half : K) (spoke : I → K) (edge : I → I → K) : I → I → K :=
  fun i j => if i=j then spoke i else half*(spoke i+spoke j-edge i j)

/-- The ten edge tests of a nondegenerate simplex (four spokes and six
sides) determine every entry of its affine-basis symmetric tensor. The
T-shared face is covered by the same result on I=Fin 3, so tangential blocks
agree when all shared edges agree in the common face basis. -/
theorem interpolate_unique (half : K) (h2 : 2*half=1)
    (spoke : I → K) (edge : I → I → K) (m : I → I → K)
    (symmetric : ∀ i j, m i j=m j i)
    (onSpokes : ∀ i, m i i=spoke i)
    (onSides : ∀ i j, i≠j → m i i+m j j-m i j-m j i=edge i j) :
    m=interpEdgeForm half spoke edge := by
  funext i j
  by_cases hi : i=j
  · subst j; simpa [interpEdgeForm] using onSpokes i
  · have h:=onSides i j hi
    have hs:=symmetric i j
    have sa:=onSpokes i
    have sb:=onSpokes j
    change m i j = ite (i=j) (spoke i) (half*(spoke i+spoke j-edge i j))
    rw [ite_eq_right hi]
    have hlin : 2*m i j=spoke i+spoke j-edge i j := by grind
    have hprod := congrArg (fun k : K => half*k) hlin
    grind

/-- Existence of the interpolation in affine coordinates, with all edge data
preserved exactly and without a regularity/approximation hypothesis. -/
theorem interpolate_exists (half : K) (h2 : 2*half=1)
    (spoke : I → K) (edge : I → I → K) (symmetric : ∀ i j, edge i j=edge j i) :
    let m:=interpEdgeForm half spoke edge
    (∀ i j, m i j=m j i) ∧ (∀ i, m i i=spoke i) ∧
    (∀ i j, i≠j → m i i+m j j-m i j-m j i=edge i j) := by
  constructor
  · intro i j
    by_cases h:i=j
    · rw [h]
    · have hj : j≠i := fun hc => h hc.symm
      have hs := symmetric i j
      simp only [interpEdgeForm,ite_eq_right h,ite_eq_right hj]
      grind
  · constructor
    · intro i; simp [interpEdgeForm]
    · intro i j h
      have hj : j≠i := fun hc => h hc.symm
      have hs := symmetric i j
      simp only [interpEdgeForm,ite_eq_right h,ite_eq_right hj]
      grind
end Polarization
end SAQG.Sections.Gravity
