import Causal.OpenBoundary
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic

/-! §12.1–12.4: construct the exterior coned-hinge normal angle directly
from the squared edge data of each actual incident simplex. This computes
the developed two-wedge segment; a chosen endpoint normalization supplies
the extra fixed adapted rapidity in OpenBoundary. -/
namespace SAQG.Causal
open scoped Topology
open Filter
noncomputable section

def DevelopedWedge.tentSq (W : DevelopedWedge) (δ : WedgeDelta) (t : ℝ) :
    TentVertex → TentVertex → ℝ
  | .old,.old | .new,.new => 0
  | .old,.new | .new,.old => δ.uAt W.geom.D t
  | .old,.shell i | .shell i,.old => δ.mOld W.xColumn W.projLength t i
  | .new,.shell i | .shell i,.new => δ.mNew W.geom.D W.xColumn W.projLength t i
  | .shell i,.shell j => W.shellSq i j

def apexGram (sq : TentVertex → TentVertex → ℝ) (p i j : TentVertex) : ℝ :=
  (sq p i + sq p j - sq i j)/2

def hingeGramDet (G : TentVertex → TentVertex → ℝ) (i j : TentVertex) : ℝ :=
  G i i*G j j-(G i j)^2

def coneProjection (G : TentVertex → TentVertex → ℝ) (i j r s : TentVertex) : ℝ :=
  G r s -
    (G j j*G r i*G i s - G i j*(G r i*G j s+G r j*G i s)+G i i*G r j*G j s) /
      hingeGramDet G i j

/-- Projection is the actual inverse of the tangent Gram system, not an
independent prescription for the normal angle. -/
theorem cone_projection_linear_system (G : TentVertex → TentVertex → ℝ)
    (i j r s : TentVertex) (n : hingeGramDet G i j ≠ 0) :
    let a := (G j j*G i s-G i j*G j s)/hingeGramDet G i j
    let b := (G i i*G j s-G i j*G i s)/hingeGramDet G i j
    a*G i i+b*G i j = G i s ∧ a*G i j+b*G j j = G j s ∧
      G r s - G r i*a-G r j*b = coneProjection G i j r s := by
  dsimp
  unfold coneProjection
  constructor
  · field_simp [n]
    unfold hingeGramDet
    ring
  · constructor
    · field_simp [n]
      unfold hingeGramDet
      ring
    · field_simp [n]
      ring

theorem north_old_hinge_tangent_det (W : DevelopedWedge) (δ : WedgeDelta) (t : ℝ)
    (dU : W.shellSq .U .U=0) (dE : W.shellSq .E₁ .E₁=0) :
    hingeGramDet (apexGram (W.tentSq δ t) .old) (.shell .U) (.shell .E₁) =
      triangleDiscriminant (δ.mOld W.xColumn W.projLength t .U)
        (δ.mOld W.xColumn W.projLength t .E₁) (W.shellSq .U .E₁)/4 := by
  simp only [hingeGramDet,apexGram,DevelopedWedge.tentSq,dU,dE]
  unfold triangleDiscriminant
  ring

def GramSignedTurn (sign u v g : ℝ) : ℝ :=
  Real.arsinh (-sign * √(g^2-u*v)/(√u*√v))

/-- The positive determinant of the two actual projected spacelike rays is
recovered from their Gram entries, including on the two opposite branches. -/
theorem normal_gram_discriminant (r s : ℝ × ℝ) :
    lorentzDot r s ^ 2 - lorentzDot r r * lorentzDot s s = (orientedDet r s)^2 := by
  unfold lorentzDot orientedDet
  ring

theorem signed_turn_from_normal_gram (x y : ℝ) (rx ry : ℝ) (hx : 0<rx) (hy : 0<ry)
    (sx sy : ℝ) (ssx : sx^2=1) (ssy : sy^2=1)
    (ord : 0 < orientedDet (spacelikeRay rx sx x) (spacelikeRay ry sy y)) :
    GramSignedTurn (sx*sy)
      (lorentzDot (spacelikeRay rx sx x) (spacelikeRay rx sx x))
      (lorentzDot (spacelikeRay ry sy y) (spacelikeRay ry sy y))
      (lorentzDot (spacelikeRay rx sx x) (spacelikeRay ry sy y)) = y-x := by
  have nx : lorentzDot (spacelikeRay rx sx x) (spacelikeRay rx sx x)=rx^2 := by
    rw [spacelike_gram,sub_self,Real.cosh_zero,mul_one]
    calc rx * rx * sx * sx = rx^2*sx^2 := by ring
         _ = _ := by rw [ssx,mul_one]
  have ny : lorentzDot (spacelikeRay ry sy y) (spacelikeRay ry sy y)=ry^2 := by
    rw [spacelike_gram,sub_self,Real.cosh_zero,mul_one]
    calc ry * ry * sy * sy = ry^2*sy^2 := by ring
         _ = _ := by rw [ssy,mul_one]
  have hm : -(sx*sy) * (-rx*ry*sx*sy*Real.sinh (y-x)) =
      (rx*ry)*Real.sinh (y-x) := by
    calc
      _ = (rx*ry)*(sx^2*sy^2)*Real.sinh (y-x) := by ring
      _ = _ := by rw [ssx,ssy,one_mul,mul_one]
  have hdiv : (-(sx*sy) * (-rx*ry*sx*sy*Real.sinh (y-x)))/(rx*ry) =
      Real.sinh (y-x) := by
    rw [hm,mul_div_cancel_left₀ _ (mul_ne_zero hx.ne' hy.ne')]
  unfold GramSignedTurn
  rw [normal_gram_discriminant, Real.sqrt_sq ord.le, nx,ny,Real.sqrt_sq hx.le,Real.sqrt_sq hy.le,
    spacelike_determinant,hdiv,Real.arsinh_sinh]

def DevelopedWedge.northOldLocalTurn (W : DevelopedWedge) (δ : WedgeDelta)
    (other : Link) (sig t : ℝ) : ℝ :=
  let G := apexGram (W.tentSq δ t) .old
  let P := coneProjection G (.shell .U) (.shell .E₁)
  GramSignedTurn sig (P .new .new) (P (.shell other) (.shell other)) (P .new (.shell other))

/-- The two exterior wedges about (old,U,E₁) use E₃ (missing E₂)
and E₂ (missing E₃). Choose the signs according to the positive
circuit. Their two-angle sum and the extra anchor are exact. -/
def DevelopedWedge.northOldTurn (W : DevelopedWedge) (δ : WedgeDelta)
    (signE₂ signE₃ anchor t : ℝ) : ℝ :=
  anchor+W.northOldLocalTurn δ .E₂ signE₂ t+W.northOldLocalTurn δ .E₃ signE₃ t

/-- Numerator and denominator of the signed rapidity are differentiated
with respect to independent squared lengths, never exterior endpoint
projection constraints. In particular the determinant and the Gram
normalization both move. -/
def gramTurnRatio (sign u v g : ℝ) : ℝ :=
  -sign * √(g^2-u*v)/(√u*√v)

def gramTurnRatioVariation (sign u v g du dv dg : ℝ) : ℝ :=
  let r := √(g^2-u*v)
  let rd := (2*g*dg-(du*v+u*dv))/(2*r)
  let D := √u * √v
  let DD := du/(2*√u)*√v+√u*(dv/(2*√v))
  (-sign*rd*D-(-sign*r)*DD)/D^2

theorem gram_signed_turn_derivative {u v g : ℝ→ℝ} {du dv dg t sign : ℝ}
    (hu : 0<u t) (hv : 0<v t) (hd : 0<g t^2-u t*v t)
    (DU : HasDerivAt u du t) (DV : HasDerivAt v dv t) (DG : HasDerivAt g dg t) :
    HasDerivAt (fun p => GramSignedTurn sign (u p) (v p) (g p))
      ((√(1+(gramTurnRatio sign (u t) (v t) (g t))^2))⁻¹ *
        gramTurnRatioVariation sign (u t) (v t) (g t) du dv dg) t := by
  have R := (((DG.pow 2).sub (DU.mul DV)).sqrt hd.ne').const_mul (-sign)
  have S := (DU.sqrt hu.ne').mul (DV.sqrt hv.ne')
  have a := (R.div S (mul_ne_zero (Real.sqrt_pos.2 hu).ne' (Real.sqrt_pos.2 hv).ne')).arsinh
  convert a using 1
  · rfl
  · norm_num [gramTurnRatio,gramTurnRatioVariation,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply]


#print axioms signed_turn_from_normal_gram
#print axioms gram_signed_turn_derivative

end
end SAQG.Causal

