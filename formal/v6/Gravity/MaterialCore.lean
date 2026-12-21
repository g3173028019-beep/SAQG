import Std

/-!
# SAQG / local material metric lift
Long theory: lift:axial, lift:curl, lift:inverse, lift:onebound and the off-shell
Euler-test argument following "Smooth metric histories, symplectic work and sources".
The claims here are local algebraic/differential steps; they do not assert that
a suitable immersion exists or that any nonlinear Nash–Moser lift is available.
-/
namespace SAQG.MaterialLift
open Lean.Grind

section Axial
variable {R : Type} [Field R]

/-- At a point on the ring let c=cos(ny), s=sin(ny), k=1/n.
Physical ε and δ are nonzero on the regular preparation. A prescribed mark m
is attained by an explicit axial slide, with the p-projection exactly zero. -/
theorem axial_slide (e d k c s m : R) (he : e≠0) (hd : d≠0)
    (hcs : c*c+s*s=1) :
    ∃ xt xz : R, (e*c*k)*xt + (d*s*k)*xz=0 ∧
                  (e*s)*xt + (-d*c)*xz=m := by
  have hei := Field.mul_inv_cancel he
  have hdi := Field.mul_inv_cancel hd
  refine ⟨s*m*e⁻¹,-c*m*d⁻¹,?_,?_⟩ <;> grind

theorem axial_det (e d k c s : R) (hcs : c*c+s*s=1) :
    (e*c*k)*(-d*c) - (d*s*k)*(e*s) = -(e*d*k) := by grind
end Axial

section Curl
variable {R : Type} [CommRing R]

/-- Coordinate partial differentiation on the scalar algebra. A derivation on a
subalgebra of real-valued smooth functions is the intended instance. -/
structure Deriv (R : Type) [CommRing R] where
  d : R → R
  map_add : ∀ f g, d (f+g)=d f+d g
  leibniz : ∀ f g, d (f*g)=d f*g+f*d g

/-- Dμ=∂μ+ωμ on the material chart (the manuscript's density convention). -/
def cov (d : Deriv R) (ω f : R) : R := d.d f + ω*f
def curl (t i : Deriv R) (ωt ωi : R) : R := t.d ωi-i.d ωt
def comm (t i : Deriv R) (ωt ωi f : R) : R :=
  cov t ωt (cov i ωi f) - cov i ωi (cov t ωt f)

/-- Derive the curvature commutator from Leibniz and commuting ordinary
partials; it is not imposed as a curvature axiom. -/
theorem covariant_commutator (t i : Deriv R) (ωt ωi f : R)
    (schwarz : t.d (i.d f) = i.d (t.d f)) :
    comm t i ωt ωi f = curl t i ωt ωi * f := by
  dsimp [comm,cov,curl]
  rw [t.map_add, i.map_add, t.leibniz, i.leibniz, schwarz]; grind

/-- First-order transport of a scalar residual implies the curl obstruction
when both its commuted partials agree. The sign choice ∂λ=ωλ is the one in
lift:curl, as opposed to the sign of the test operator D. -/
theorem curl_kills_residual (t i : Deriv R) (ωt ωi l : R)
    (schwarz : t.d (i.d l) = i.d (t.d l))
    (hT : t.d l=ωt*l) (hI : i.d l=ωi*l) :
    curl t i ωt ωi * l = 0 := by
  rw [hI,hT,t.leibniz,i.leibniz,hT,hI] at schwarz
  dsimp [curl]; grind

/-- Solve for the missing tenth contraction: if Σ F_ti² is a unit on this
regular neighborhood, take Lᵢ=f Fᵢ/Σ F². Explicitly the sum of the three
commutators is f. No division is made at points where the curl vanishes.
In a smooth scalar *ring*, an inverse on this neighborhood is an input. -/
theorem missing_contraction (t x z y : Deriv R) (wt wx wz wy f inv : R)
    (sx : ∀ u, t.d (x.d u)=x.d (t.d u))
    (sz : ∀ u, t.d (z.d u)=z.d (t.d u))
    (sy : ∀ u, t.d (y.d u)=y.d (t.d u))
    (unit : ((curl t x wt wx)^2+(curl t z wt wz)^2+(curl t y wt wy)^2)*inv=1) :
    ∃ Lx Lz Ly : R, comm t x wt wx Lx+comm t z wt wz Lz+comm t y wt wy Ly=f := by
  refine ⟨f*(curl t x wt wx)*inv, f*(curl t z wt wz)*inv, f*(curl t y wt wy)*inv, ?_⟩
  rw [covariant_commutator _ _ _ _ _ (sx _),covariant_commutator _ _ _ _ _ (sz _),
      covariant_commutator _ _ _ _ _ (sy _)]
  grind

theorem no_residual (Fx Fz Fy inv l : R)
    (unit : (Fx^2+Fz^2+Fy^2)*inv=1)
    (hx : Fx*l=0) (hz : Fz*l=0) (hy : Fy*l=0) : l=0 := by
  calc
    l = l*((Fx^2+Fz^2+Fy^2)*inv) := by rw [unit]; grind
    _ = 0 := by grind
end Curl

section Harmonic
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- First harmonic determinant is strictly positive on the circle if its
discriminant satisfies the strict margin in lift:onebound. -/
theorem first_harmonic (s c c₁ c₂ : R) (circle : s^2+c^2=1)
    (margin : c₂^2<4*(1+c₁)) :
    0 < s^2+(1+c₁)*c^2+c₂*s*c := by
  by_cases hc : c=0
  · subst c
    have eq : s^2 = 1 := by grind
    rw [eq]
    grind
  · have pos : 0<c^2 := OrderedRing.sq_pos hc
    have d : 0<4*(1+c₁)-c₂^2 := by grind
    have hp := OrderedRing.mul_pos pos d
    have hsq := OrderedRing.sq_nonneg (a:=2*s+c₂*c)
    grind
end Harmonic

section Stationarity
variable {R : Type} [CommRing R]
/-- The compact material variations v supply tests DR(w)=w+T(Lw), not
necessarily every w literally. Axial invariance cancels the gauge term.
This is the pointwise pairing form of R*D*e=e, applicable to compact
Euler tests. The types need only an addition on the space of output tests. -/
theorem material_stationarity_iff {V W G : Type} [Add W] (D : V → W)
    (lift : W → V) (T : G → W) (L : W → G) (e : W → R)
    (rightModGauge : ∀ w, D (lift w)=w+T (L w))
    (linear : ∀ u v, e (u+v)=e u+e v) (invariant : ∀ g, e (T g)=0) :
    (∀ v, e (D v)=0) ↔ ∀ w, e w=0 := by
  constructor
  · intro hv w
    have h:=hv (lift w)
    rw [rightModGauge,linear,invariant] at h
    grind
  · intro hw v; exact hw (D v)

/-- On-shell retarded-force equation at the algebraic level: H maps the response
to its source and annihilates pure axial increments. Does not assert existence
or causality of the Green operator G, nor support preservation of the lift. -/
theorem lifted_response {V W G F E : Type} [Add W] [Add F] [Zero F]
    (D : V → W) (lift : W → V) (T : G → W) (L : W → G)
    (H : W → F) (pull : F → E) (resp : F → W) (s : F)
    (rightModGauge : ∀ w, D (lift w)=w+T (L w))
    (Hadd : ∀ w₁ w₂, H (w₁+w₂)=H w₁+H w₂)
    (Hnull : ∀ g, H (T g)=0) (hz : ∀ f : F, f+0=f)
    (green : H (resp s)=s) :
    pull (H (D (lift (resp s)))) = pull s := by
  rw [rightModGauge,Hadd,Hnull,hz,green]
end Stationarity
end SAQG.MaterialLift
