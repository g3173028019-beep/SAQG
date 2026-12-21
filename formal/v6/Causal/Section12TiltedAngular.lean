import Causal.AngularRows
import Mathlib.Tactic
/-! Pin 45f0de4, TeX 3828–3874. Exact lateral-star contraction of the
same signed angular bracket as the straight bipyramid; polar and equatorial
stars have three and four wedges. All off-axis factors are retained.
The algebra here starts at the signed angle-derivative bracket, not at an
assumed formula for any contracted row or the reduced time interval. -/
namespace SAQG.Causal.Section12
noncomputable section
set_option maxHeartbeats 1800000

private theorem pair_weighted (r s u v u' v' d f N Z G : ℝ)
    (hd : d≠0) (hf : f≠0) (hz : Z≠0) :
    wedgeBracket r u s u' N (d^2*Z) (d*G)/d +
    wedgeBracket r v s v' N (f^2*Z) (-f*G)/f =
      (r*(u'/d+v'/f)+s*(u/d+v/f))/2-G/(2*Z)*(u*u'/d^2-v*v'/f^2) := by
  unfold wedgeBracket
  by_cases hn : N=0
  · subst N;simp only [div_zero,zero_add];field_simp;ring
  · field_simp;ring

/-- Four actual oriented brackets at an equatorial ray with opposite polar
projections dZ and -fZ. The sum of the two remaining projected equatorial
rays has scalar product -3h⟨Z,Z⟩ with Z, giving the diagonal difference. -/
theorem four_angular_brackets (r₁ r₂ s₁ s₂ u v u' v' d f N₁ N₂ Z G₁ G₂ h : ℝ)
    (hd : d≠0) (hf : f≠0) (hz : Z≠0) (geom : G₁+G₂ = -3*h*Z) :
    (wedgeBracket r₁ u s₁ u' N₁ (d^2*Z) (d*G₁)/d +
    wedgeBracket r₁ v s₁ v' N₁ (f^2*Z) (-f*G₁)/f) +
    (wedgeBracket r₂ u s₂ u' N₂ (d^2*Z) (d*G₂)/d +
    wedgeBracket r₂ v s₂ v' N₂ (f^2*Z) (-f*G₂)/f) =
      ((r₁+r₂)*(u'/d+v'/f)+(s₁+s₂)*(u/d+v/f)+3*h*(u*u'/d^2-v*v'/f^2))/2 := by
  rw [pair_weighted _ _ _ _ _ _ _ _ _ _ _ hd hf hz,
      pair_weighted _ _ _ _ _ _ _ _ _ _ _ hd hf hz]
  have g : G₂ = -3*h*Z-G₁ := by linarith
  rw [g];field_simp;ring

/-- Remove the projection along the equatorial ray from the four-bracket
result: κ=⟨Z,e⟩/⟨e,e⟩. Earlier diagonal terms do not vanish individually. -/
theorem projected_equatorial_sum (Er Es ri si u v u' v' d f h κ : ℝ)
    (hd : d≠0) (hf : f≠0) :
    (Er+3*h*κ*ri)*((u'-d*κ*si)/d+(v'+f*κ*si)/f) +
    (Es+3*h*κ*si)*((u-d*κ*ri)/d+(v+f*κ*ri)/f) +
    3*h*((u-d*κ*ri)*(u'-d*κ*si)/d^2-(v+f*κ*ri)*(v'+f*κ*si)/f^2) =
    Er*(u'/d+v'/f)+Es*(u/d+v/f)+3*h*(u*u'/d^2-v*v'/f^2) := by
  field_simp;ring

/-- The two geometric relations used in the four-wedge sum are consequences
of linear projection and the actual shifted equator sum, even in indefinite
signature. No Euclidean rotational symmetry of lengths enters. -/
theorem transverse_equator_relations {V : Type*} [AddCommGroup V] [Module ℝ V]
    (i j k z : V) (g : V →ₗ[ℝ] ℝ) (F : V →ₗ[ℝ] V) (L : V →ₗ[ℝ] ℝ)
    (h : ℝ) (affine : i+j+k=(-3*h) • z) (kill : F i=0) (gii : g i≠0) :
    (g j+g k)/(g i) = -1-3*h*(g z/g i) ∧
      L (F j)+L (F k) = -3*h*L (F z) := by
  have e := congrArg g affine
  have t := congrArg (L.comp F) affine
  simp only [map_add,map_smul,smul_eq_mul] at e t
  simp only [LinearMap.comp_apply,kill,map_zero,zero_add] at t
  constructor
  · field_simp;linarith
  · exact t

/-- Three-wedge polar sum, retaining all hatted components. Their total
projection coefficient is exactly -3h/d at the northern pole and +3h/f at
the southern pole. σ permits both signs without a symmetry substitution. -/
theorem three_polar_brackets (r₁ r₂ r₃ s₁ s₂ s₃ ri si k₁ k₂ k₃ A B C G J K σ h d : ℝ)
    (ha : A≠0) (hb : B≠0) (hc : C≠0)
    (ga : G+J = -A) (gb : G+K = -B) (gc : J+K = -C)
    (proj : k₁+k₂+k₃ = -3*σ*h/d) :
    (wedgeBracket (r₁-k₁*ri) (r₂-k₂*ri) (s₁-k₁*si) (s₂-k₂*si) A B G+
     wedgeBracket (r₁-k₁*ri) (r₃-k₃*ri) (s₁-k₁*si) (s₃-k₃*si) A C J+
     wedgeBracket (r₂-k₂*ri) (r₃-k₃*ri) (s₂-k₂*si) (s₃-k₃*si) B C K)/d =
      ((r₁+r₂+r₃)+3*σ*h/d*ri)*((s₁+s₂+s₃)+3*σ*h/d*si)/(2*d) := by
  rw [polar_star_sum _ _ _ _ _ _ _ _ _ _ _ _ ga gb gc ha hb hc]
  have v (a b c w : ℝ) : a-k₁*w+(b-k₂*w)+(c-k₃*w)=a+b+c+3*σ*h/d*w := by
    calc
      _ = a+b+c-(k₁+k₂+k₃)*w := by ring
      _ = _ := by rw [proj];ring
  rw [v,v];ring

/-- Three independent aggregates of a factored variation, no replacement
of the nonsymmetric E₁,E₂,E₃ individual measured lengths by an equal length. -/
structure StarColumn where
  E : ℝ
  U : ℝ
  V : ℝ

def polarMix (h : ℝ) (r : StarColumn) := r.U/(1-h)+r.V/(1+h)
def covPlus (h : ℝ) (r : StarColumn) := r.E+3*h*r.U/(1-h)
def covMinus (h : ℝ) (r : StarColumn) := r.E-3*h*r.V/(1+h)
def equatorialCoeff (h : ℝ) (r s : StarColumn) :=
  r.E*polarMix h s+s.E*polarMix h r+3*h*(r.U*s.U/(1-h)^2-r.V*s.V/(1+h)^2)
def sumLengthAngles (h E U V : ℝ) (r s : StarColumn) :=
  3*E*equatorialCoeff h r s+
    U/(1-h)*covPlus h r*covPlus h s + V/(1+h)*covMinus h r*covMinus h s

def tipCol (h k t : ℝ) : StarColumn := ⟨3*(t+h*k),t-(1-h)*k,t+(1+h)*k⟩
def northCol : StarColumn := ⟨0,1,0⟩
def southCol : StarColumn := ⟨0,0,1⟩

/-- All three off-axis pole-row coefficients from the genuine angular sum
and the two endpoint columns of the varied Gram. t=√a_b x, s=√a_b y;
k=⟨T_b,z⟩/√a_b disappears by calculation, not by choosing equal lengths. -/
theorem tilted_three_contractions (h k t s E U V : ℝ) (hd : 1-h≠0) (hf : 1+h≠0) :
    sumLengthAngles h E U V northCol (tipCol h k s) =
      9*s*(E+h*U/(1-h))/(1-h)^2 ∧
    sumLengthAngles h E U V southCol (tipCol h k t) =
      9*t*(E-h*V/(1+h))/(1+h)^2 ∧
    sumLengthAngles h E U V (tipCol h k t) (tipCol h k s) =
      18*t*s*(2*E/((1-h)*(1+h))^2+
        (U/(1-h)^3+V/(1+h)^3)/2) := by
  simp only [sumLengthAngles,equatorialCoeff,polarMix,covPlus,covMinus,tipCol,northCol,southCol]
  constructor
  · field_simp;ring
  constructor <;> field_simp <;> ring

#print axioms four_angular_brackets
#print axioms projected_equatorial_sum
#print axioms transverse_equator_relations
#print axioms three_polar_brackets
#print axioms tilted_three_contractions
end
end SAQG.Causal.Section12
