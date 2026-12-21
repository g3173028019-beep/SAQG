import Causal.FiniteStep
/-! §§12.2–12.3, wedge:gram through wedge:rows. Signed wedge variation is
the supplied normal-plane differentiation input, not a Euclidean angle. -/
namespace SAQG.Causal
open Lean.Grind
variable {K : Type} [Field K]

/-- Bilinear value of the wedge angular bracket for a pair of adjacent rays,
without the global signed prefactor −d_i/𝒱. -/
def wedgeBracket (u v u' v' normU normV inner : K) : K :=
  (u*v'+v*u')/2 - (inner/2)*(u*u'/normU+v*v'/normV)

/-- At an equatorial ray the other equatorial rays have opposite projections,
and the two polar rays have opposite projections. Their background inner
products occur with alternating signs. No assumption on variation components. -/
theorem equatorial_star_sum (e₁ e₂ p₁ p₂ e₁' e₂' p₁' p₂' E P G : K) :
    (wedgeBracket e₁ p₁ e₁' p₁' E P G +
     wedgeBracket e₁ p₂ e₁' p₂' E P (-G) +
     wedgeBracket e₂ p₁ e₂' p₁' E P (-G) +
     wedgeBracket e₂ p₂ e₂' p₂' E P G) =
      ((e₁+e₂)*(p₁'+p₂')+(p₁+p₂)*(e₁'+e₂'))/2 := by
  simp only [wedgeBracket, Field.div_eq_mul_inv]; grind

/-- At a polar ray all three projected equatorial rays sum to zero.
Each row off-diagonal sum equals minus its diagonal entry. -/
theorem polar_star_sum (r₁ r₂ r₃ s₁ s₂ s₃ d₁ d₂ d₃ g₁₂ g₁₃ g₂₃ : K)
    (h₁ : g₁₂+g₁₃ = -d₁) (h₂ : g₁₂+g₂₃ = -d₂) (h₃ : g₁₃+g₂₃ = -d₃)
    (n₁ : d₁ ≠ 0) (n₂ : d₂ ≠ 0) (n₃ : d₃ ≠ 0) :
    wedgeBracket r₁ r₂ s₁ s₂ d₁ d₂ g₁₂ +
    wedgeBracket r₁ r₃ s₁ s₃ d₁ d₃ g₁₃ +
    wedgeBracket r₂ r₃ s₂ s₃ d₂ d₃ g₂₃ =
    (r₁+r₂+r₃)*(s₁+s₂+s₃)/2 := by
  have c₁ := Field.mul_inv_cancel n₁
  have c₂ := Field.mul_inv_cancel n₂
  have c₃ := Field.mul_inv_cancel n₃
  simp only [wedgeBracket, Field.div_eq_mul_inv]
  grind

/-- The original two sums of the column ell vanish in the developed frame
because both sets of shell vectors have vector sum zero. -/
def tipColumn (s p : K) (ell : LinkData K) : LinkData K := fun i => s*p-ell i

theorem column_equator (s p : K) (ell : LinkData K) (h : equatorSum ell=0) :
    equatorSum (tipColumn s p ell) = 3*s*p := by
  simp [equatorSum] at h
  simp [equatorSum, tipColumn]
  grind

theorem column_pole (s p : K) (ell : LinkData K) (h : poleSum ell=0) :
    poleSum (tipColumn s p ell) = 2*s*p := by
  simp [poleSum] at h
  simp [poleSum, tipColumn]
  grind

def unitLink (j : Link) : LinkData K := fun i => if i=j then 1 else 0

section Sign
variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

/-- Contraction of the signed summed pure Gram column r⊙s against A_{i,u},
after cancelling d_i. For eq:step the weighted equator and pole sums are
3L and 2(Z+a*x*y), derived from three equatorial and two polar links. -/
def StepGeometry.contractAngle (S : StepGeometry K) (r s : LinkData K) : K :=
  -S.charge * ((3*S.L)*(equatorSum r*poleSum s+poleSum r*equatorSum s) +
    (2*(S.poles+S.a*S.x*S.y))*(equatorSum r*equatorSum s))/(8*S.volume*S.D)

private theorem rescale (n d e : K) : (2*n)/(2*d*e)=n/(d*e) := by
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.inv_mul, Field.inv_mul, Field.inv_mul]
  have h : (2:K)*(2:K)⁻¹=1 := Field.mul_inv_cancel (by grind)
  grind

theorem StepGeometry.angle_row_uu (S : StepGeometry K) (ell : LinkData K)
    (e : equatorSum ell=0) (p : poleSum ell=0) :
    S.contractAngle (tipColumn S.sqrtA S.x ell) (tipColumn S.sqrtA S.y ell) / S.D^2 =
      S.Huu := by
  unfold StepGeometry.contractAngle StepGeometry.Huu
  rw [column_equator _ _ _ e, column_equator _ _ _ e, column_pole _ _ _ p, column_pole _ _ _ p,
      Field.div_div_left]
  have h₁ : 8*S.volume*S.D * S.D^2 = 2*(4*S.volume*S.D^3)*1 := by grind
  rw [h₁]
  have h₂ : -S.charge*(3*S.L*(3*S.sqrtA*S.x*(2*S.sqrtA*S.y)+2*S.sqrtA*S.x*(3*S.sqrtA*S.y))+
        (2*(S.poles+S.a*S.x*S.y))*(3*S.sqrtA*S.x*(3*S.sqrtA*S.y))) =
        2*(-(9*S.charge*S.a*S.x*S.y*S.H)) := by
    unfold StepGeometry.L StepGeometry.H StepGeometry.a
    grind
  rw [h₂, rescale, Semiring.mul_one]

omit [LE K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem StepGeometry.angle_row_uU (S : StepGeometry K) (ell : LinkData K)
    (e : equatorSum ell=0) (p : poleSum ell=0) :
    S.contractAngle (unitLink .U) (tipColumn S.sqrtA S.y ell) / S.D = S.HuU := by
  unfold StepGeometry.contractAngle StepGeometry.HuU
  rw [column_equator _ _ _ e, column_pole _ _ _ p, Field.div_div_left]
  have hd : 8*S.volume*S.D*S.D=8*S.volume*S.D^2 := by grind
  rw [hd]
  congr 1
  simp [equatorSum, poleSum, unitLink]
  grind

omit [LE K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem StepGeometry.angle_row_uV (S : StepGeometry K) (ell : LinkData K)
    (e : equatorSum ell=0) (p : poleSum ell=0) :
    -(S.contractAngle (unitLink .V) (tipColumn S.sqrtA S.x ell) / S.D) = S.HuV := by
  unfold StepGeometry.contractAngle StepGeometry.HuV
  rw [column_equator _ _ _ e, column_pole _ _ _ p, Field.div_div_left]
  have hd : 8*S.volume*S.D*S.D=8*S.volume*S.D^2 := by grind
  rw [hd]
  simp [equatorSum, poleSum, unitLink, Field.div_eq_mul_inv]
  grind

end Sign

#print axioms polar_star_sum
#print axioms equatorial_star_sum
#print axioms StepGeometry.angle_row_uu
#print axioms StepGeometry.angle_row_uU
#print axioms StepGeometry.angle_row_uV
end SAQG.Causal
