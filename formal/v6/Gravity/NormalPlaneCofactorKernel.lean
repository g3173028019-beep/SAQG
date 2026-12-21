import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! §29 original rank-one null test in actual symmetric strain coordinates.
Coordinates a,b,c are the diagonal, d,e,f are xy,xz,yz. An unrestricted
real homogeneous quadratic is represented by its 21 coefficients.
All fifteen actual quartic restrictions are recovered by rational
evaluation, without fitting a normal-plane model. -/
noncomputable section
namespace SAQG.Full.Gravity.Section29

structure StrainQuadratic where
  aa : ℝ
  ab : ℝ
  ac : ℝ
  ad : ℝ
  ae : ℝ
  af : ℝ
  bb : ℝ
  bc : ℝ
  bd : ℝ
  be : ℝ
  bf : ℝ
  cc : ℝ
  cd : ℝ
  ce : ℝ
  cf : ℝ
  dd : ℝ
  de : ℝ
  df : ℝ
  ee : ℝ
  ef : ℝ
  ff : ℝ

def StrainQuadratic.eval (q : StrainQuadratic) (a b c d e f : ℝ) : ℝ :=
  q.aa*a*a + q.ab*a*b + q.ac*a*c +
  q.ad*a*d + q.ae*a*e + q.af*a*f +
  q.bb*b*b + q.bc*b*c + q.bd*b*d +
  q.be*b*e + q.bf*b*f + q.cc*c*c +
  q.cd*c*d + q.ce*c*e + q.cf*c*f +
  q.dd*d*d + q.de*d*e + q.df*d*f +
  q.ee*e*e + q.ef*e*f + q.ff*f*f

def StrainQuadratic.rankOne (q : StrainQuadratic) (x y z : ℝ) : ℝ :=
  q.eval (x*x) (y*y) (z*z) (x*y) (x*z) (y*z)

/-- Exact factorization through the six actual cofactors, with dimensionless
coordinates in an orthonormal frame. -/
def StrainQuadratic.cofactorForm (q : StrainQuadratic) (a b c d e f : ℝ) : ℝ :=
  q.bc*(b*c-f*f) + q.ac*(a*c-e*e) + q.ab*(a*b-d*d) +
    q.ef*(e*f-c*d) + q.df*(d*f-b*e) + q.de*(d*e-a*f)

set_option maxHeartbeats 1200000 in
theorem rankOne_null_cofactor_coefficients (q : StrainQuadratic)
    (h : ∀ x y z : ℝ, q.rankOne x y z = 0) :

    q.aa = 0 ∧
    q.ab+q.dd = 0 ∧
    q.ac+q.ee = 0 ∧
    q.ad = 0 ∧
    q.ae = 0 ∧
    q.af+q.de = 0 ∧
    q.bb = 0 ∧
    q.bc+q.ff = 0 ∧
    q.bd = 0 ∧
    q.be+q.df = 0 ∧
    q.bf = 0 ∧
    q.cc = 0 ∧
    q.cd+q.ef = 0 ∧
    q.ce = 0 ∧
    q.cf = 0 := by

  have h0 := h 0 0 1

  have h1 := h 0 1 0

  have h2 := h 1 0 0

  have h3 := h 0 1 1

  have h4 := h 1 0 1

  have h5 := h 1 1 0

  have h6 := h (-1) 0 1

  have h7 := h (-1) 1 0

  have h8 := h 0 (-1) 1

  have h9 := h 1 1 1

  have h10 := h (-1) 1 1

  have h11 := h 1 (-1) 1

  have h12 := h 0 1 2

  have h13 := h 1 0 2

  have h14 := h 1 2 0

  simp only [StrainQuadratic.rankOne,StrainQuadratic.eval] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩

  · linear_combination (1:ℝ)*h2

  · linear_combination (-1:ℝ)*h1 + (-1:ℝ)*h2 + ((1:ℝ)/2)*h5 + ((1:ℝ)/2)*h7

  · linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h2 + ((1:ℝ)/2)*h4 + ((1:ℝ)/2)*h6

  · linear_combination (2:ℝ)*h1 + ((-1:ℝ)/2)*h2 + (1:ℝ)*h5 + ((-1:ℝ)/3)*h7 + ((-1:ℝ)/6)*h14

  · linear_combination (2:ℝ)*h0 + ((-1:ℝ)/2)*h2 + (1:ℝ)*h4 + ((-1:ℝ)/3)*h6 + ((-1:ℝ)/6)*h13

  · linear_combination (1:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h3 + ((-1:ℝ)/2)*h4 + ((-1:ℝ)/2)*h5 + ((-1:ℝ)/2)*h6 + ((-1:ℝ)/2)*h7 + ((1:ℝ)/2)*h9 + ((1:ℝ)/2)*h10

  · linear_combination (1:ℝ)*h1

  · linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + ((1:ℝ)/2)*h3 + ((1:ℝ)/2)*h8

  · linear_combination (-2:ℝ)*h1 + ((1:ℝ)/2)*h2 + ((-1:ℝ)/2)*h5 + ((-1:ℝ)/6)*h7 + ((1:ℝ)/6)*h14

  · linear_combination (1:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + ((-1:ℝ)/2)*h3 + (-1:ℝ)*h4 + ((-1:ℝ)/2)*h5 + ((-1:ℝ)/2)*h7 + ((-1:ℝ)/2)*h8 + ((1:ℝ)/2)*h9 + ((1:ℝ)/2)*h11

  · linear_combination (2:ℝ)*h0 + ((-1:ℝ)/2)*h1 + (1:ℝ)*h3 + ((-1:ℝ)/3)*h8 + ((-1:ℝ)/6)*h12

  · linear_combination (1:ℝ)*h0

  · linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + ((1:ℝ)/2)*h3 + ((1:ℝ)/2)*h4 + ((1:ℝ)/2)*h6 + (1:ℝ)*h7 + ((1:ℝ)/2)*h8 + ((-1:ℝ)/2)*h10 + ((-1:ℝ)/2)*h11

  · linear_combination (-2:ℝ)*h0 + ((1:ℝ)/2)*h2 + ((-1:ℝ)/2)*h4 + ((-1:ℝ)/6)*h6 + ((1:ℝ)/6)*h13

  · linear_combination (-2:ℝ)*h0 + ((1:ℝ)/2)*h1 + ((-1:ℝ)/2)*h3 + ((-1:ℝ)/6)*h8 + ((1:ℝ)/6)*h12


theorem rankOne_null_iff_cofactor (q : StrainQuadratic) :
    (∀ x y z : ℝ, q.rankOne x y z=0) ↔
      ∀ a b c d e f : ℝ, q.eval a b c d e f=q.cofactorForm a b c d e f := by
  constructor
  · intro h a b c d e f
    rcases rankOne_null_cofactor_coefficients q h with ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14⟩
    unfold StrainQuadratic.eval StrainQuadratic.cofactorForm
    linear_combination a*a*p0 + d*d*p1 + e*e*p2 + a*d*p3 + a*e*p4 + a*f*p5 + b*b*p6 + f*f*p7 + b*d*p8 + b*e*p9 + b*f*p10 + c*c*p11 + c*d*p12 + c*e*p13 + c*f*p14
  · intro h x y z
    unfold StrainQuadratic.rankOne
    rw [h]
    unfold StrainQuadratic.cofactorForm
    ring

/-- If all three pure axial rays cost zero and all three normal-plane
restrictions are those in the original source, the diagonal coefficients
and measured slopes are linked, without a rotation of the specimen. -/
theorem three_normal_axes_readback (q : StrainQuadratic) (F Z : Fin 3 → ℝ)
    (h0 : ∀ u v : ℝ, q.eval u v v 0 0 0 = -4*F 0*u*v-4*Z 0*v*v)
    (h1 : ∀ u v : ℝ, q.eval v u v 0 0 0 = -4*F 1*u*v-4*Z 1*v*v)
    (h2 : ∀ u v : ℝ, q.eval v v u 0 0 0 = -4*F 2*u*v-4*Z 2*v*v) :
    q.aa=0 ∧ q.bb=0 ∧ q.cc=0 ∧
    q.bc = -4*Z 0 ∧ q.ac = -4*Z 1 ∧ q.ab = -4*Z 2 ∧
    F 0=Z 1+Z 2 ∧ F 1=Z 0+Z 2 ∧ F 2=Z 0+Z 1 := by
  have a := h0 1 0
  have b := h1 1 0
  have c := h2 1 0
  have a' := h0 0 1
  have b' := h1 0 1
  have c' := h2 0 1
  have A := h0 1 1
  have B := h1 1 1
  have C := h2 1 1
  simp only [StrainQuadratic.eval,mul_zero,mul_one,add_zero,zero_add,sub_zero] at a b c a' b' c' A B C
  refine ⟨a,b,c,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [a,b,c,a',b',c',A,B,C]

theorem three_clocks (F Z : Fin 3 → ℝ)
    (h0 : F 0=Z 1+Z 2) (h1 : F 1=Z 0+Z 2) (h2 : F 2=Z 0+Z 1) :
    2*Z 0/F 0=(F 1+F 2-F 0)/F 0 ∧
    2*Z 1/F 1=(F 0+F 2-F 1)/F 1 ∧
    2*Z 2/F 2=(F 0+F 1-F 2)/F 2 := by
  rw [h0,h1,h2]
  refine ⟨congrArg (fun n : ℝ => n/(Z 1+Z 2)) ?_,
    congrArg (fun n : ℝ => n/(Z 0+Z 2)) ?_,
    congrArg (fun n : ℝ => n/(Z 0+Z 1)) ?_⟩ <;> ring

theorem three_equal_nonzero_clocks (F Z : Fin 3 → ℝ)
    (h0 : F 0=Z 1+Z 2) (h1 : F 1=Z 0+Z 2) (h2 : F 2=Z 0+Z 1)
    (u : F 0=F 1) (v : F 0=F 2) (h : F 0≠0) :
    2*Z 0/F 0=1 ∧ 2*Z 1/F 1=1 ∧ 2*Z 2/F 2=1 := by
  obtain ⟨a,b,c⟩ := three_clocks F Z h0 h1 h2
  rw [a,b,c,←u,←v]
  simp [h]

#print axioms rankOne_null_cofactor_coefficients
#print axioms rankOne_null_iff_cofactor
#print axioms three_normal_axes_readback
#print axioms three_clocks
#print axioms three_equal_nonzero_clocks
end SAQG.Full.Gravity.Section29
