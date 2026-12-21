import Std
/-! §12.2–12.5 of SAQG revised sixth-edition technical manuscript.
Length data, transverse metric rows, stationary tent-pole elimination. -/
namespace SAQG.Causal
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
    [Std.IsLinearOrder K] [OrderedRing K]

inductive Link | E₁ | E₂ | E₃ | U | V deriving DecidableEq, Repr
abbrev LinkData (K : Type) := Link → K
structure DisplacementCovector (K : Type) where
  t : K
  e₁ : K
  e₂ : K
  polar : K
  deriving Repr

/-- q^♭ as applied to T and a spatial basis formed by E₁, E₂ and U.
E₃ is −E₁−E₂, V is −U. This is an exact oblique coordinate basis,
not a replacement of the paper's equilateral shell by a non-equilateral one. -/
def tipDifferential (p : K) (q : DisplacementCovector K) : LinkData K
  | .E₁ => 2*(p*q.t-q.e₁)
  | .E₂ => 2*(p*q.t-q.e₂)
  | .E₃ => 2*(p*q.t+q.e₁+q.e₂)
  | .U => 2*(p*q.t-q.polar)
  | .V => 2*(p*q.t+q.polar)

def equatorSum (m : LinkData K) : K := m .E₁ + m .E₂ + m .E₃
def poleSum (m : LinkData K) : K := m .U + m .V

def gaugeInvariant (m : LinkData K) : K := poleSum m - (2/3)*equatorSum m
def physicalQ (p : K) (m : LinkData K) : K := gaugeInvariant m / p

def readCovector (p : K) (m : LinkData K) : DisplacementCovector K :=
  let M := equatorSum m / 6
  ⟨M/p, M - m .E₁ / 2, M - m .E₂ / 2, M - m .U / 2⟩

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
private theorem div_one_test {n : K} (hn : n ≠ 0) : n⁻¹*n = 1 := Field.inv_mul_cancel hn

theorem q_removes_tip (p : K) (q : DisplacementCovector K) :
    gaugeInvariant (tipDifferential p q) = 0 := by
  unfold gaugeInvariant poleSum equatorSum
  simp only [tipDifferential, Field.div_eq_mul_inv]
  have h : (3:K)⁻¹*3=1 := div_one_test (by grind)
  grind

theorem tip_rows_left_inverse (p : K) (hp : p ≠ 0) (q : DisplacementCovector K) :
    readCovector p (tipDifferential p q) = q := by
  have hp' := div_one_test hp
  have h₂ : (2:K)⁻¹*2=1 := div_one_test (by grind)
  have h₆ : (6:K)⁻¹*6=1 := div_one_test (by grind)
  cases q with
  | mk t e₁ e₂ polar =>
    simp only [readCovector, equatorSum, tipDifferential, Field.div_eq_mul_inv,
      DisplacementCovector.mk.injEq]
    grind

/-- A polar deformed shell contributes only to the U row, with the actual
normal contraction from wedge:coordinate and no imposed constancy of Q. -/
def polarNormalChange (p normalRate : K) : LinkData K
  | .U => p*normalRate
  | _ => 0

theorem polar_q_constant (p n : K) (hp : p ≠ 0) :
    physicalQ p (polarNormalChange p n) = n := by
  unfold physicalQ gaugeInvariant poleSum equatorSum
  simp only [polarNormalChange, Field.div_eq_mul_inv]
  have h := div_one_test hp
  grind

/-- A section of the five length increments parameterized by a tip shift
and the physical coordinate. Exact quotient, not just a dimension count. -/
theorem cut_coord_decomposition (p : K) (hp : p ≠ 0) (m : LinkData K) :
    ∃ q : DisplacementCovector K, ∀ i,
      m i = tipDifferential p q i +
        (if i = Link.V then p * physicalQ p m else 0) := by
  refine ⟨readCovector p m, ?_⟩
  have hp' := div_one_test hp
  have h₂ : (2:K)⁻¹*2=1 := div_one_test (by grind)
  have h₃ : (3:K)⁻¹*3=1 := div_one_test (by grind)
  have h₆ : (6:K)⁻¹*6=1 := div_one_test (by grind)
  intro i
  cases i <;>
    simp [readCovector, tipDifferential, physicalQ, gaugeInvariant, equatorSum,
      poleSum, Field.div_eq_mul_inv] <;> grind

/-- Balanced source impulse Σ weights_i δm_i. The five coefficients are
not separately assigned or approximated: they are the linear functional I Q. -/
def sourceWork (I p : K) (m : LinkData K) : K := I * physicalQ p m

theorem balanced_source_is_invariant (I p : K) (q : DisplacementCovector K) :
    sourceWork I p (tipDifferential p q) = 0 := by
  simp [sourceWork, physicalQ, q_removes_tip, Field.div_eq_mul_inv, Semiring.zero_mul,
    Semiring.mul_zero]

/-- Positive branch of the stationary pole, a is the squared slope and
sqrtA its independently geometrically measured positive root. D is derived. -/
structure StepGeometry (K : Type) [LT K] [OfNat K 0] where
  sqrtA : K
  equator : K
  poles : K
  volume : K
  charge : K
  x : K
  y : K
  sqrtA_pos : 0 < sqrtA
  equator_pos : 0 < equator
  poles_pos : 0 < poles
  volume_pos : 0 < volume
  charge_pos : 0 < charge
  x_pos : 0 < x
  ordered : x < y

namespace StepGeometry
def a (S : StepGeometry K) : K := S.sqrtA^2
def D (S : StepGeometry K) : K := S.sqrtA*(S.y-S.x)
def L (S : StepGeometry K) : K := S.equator+S.a*S.x*S.y
def H (S : StepGeometry K) : K := 2*S.equator+S.poles+3*S.a*S.x*S.y

theorem D_pos (S : StepGeometry K) : 0 < S.D := by
  unfold D
  exact OrderedRing.mul_pos S.sqrtA_pos (OrderedAdd.sub_pos_iff.mpr S.ordered)

theorem L_pos (S : StepGeometry K) : 0 < S.L := by
  have h := Std.lt_trans S.x_pos S.ordered
  have h' : 0 < S.a := OrderedRing.sq_pos (Preorder.ne_of_gt S.sqrtA_pos)
  have h'' := OrderedRing.mul_pos (OrderedRing.mul_pos h' S.x_pos) h
  unfold L
  have he := S.equator_pos
  grind

theorem H_pos (S : StepGeometry K) : 0 < S.H := by
  have h := Std.lt_trans S.x_pos S.ordered
  have h' : 0 < S.a := OrderedRing.sq_pos (Preorder.ne_of_gt S.sqrtA_pos)
  have h'' := OrderedRing.mul_pos (OrderedRing.mul_pos
    (OrderedRing.mul_pos (show (0:K)<3 by grind) h') S.x_pos) h
  unfold H
  have he := S.equator_pos
  have hz := S.poles_pos
  grind

/-- Rows after carrying out the angular contractions, Eq. wedge:rows.
The hatted Gram derivative/normal-angle step is verified separately. -/
def Huu (S : StepGeometry K) : K := -(9*S.charge*S.a*S.x*S.y*S.H)/(4*S.volume*S.D^3)
def HuU (S : StepGeometry K) : K := -(9*S.charge*S.sqrtA*S.y*S.L)/(8*S.volume*S.D^2)
def HuV (S : StepGeometry K) : K := (9*S.charge*S.sqrtA*S.x*S.L)/(8*S.volume*S.D^2)

omit [Std.LawfulOrderLT K] in
private theorem mulP {a b : K} (ha : 0<a) (hb : 0<b) : 0<a*b := OrderedRing.mul_pos ha hb
private theorem divP {a b : K} (ha : 0<a) (hb : 0<b) : 0<a/b := by
  rw [Field.div_eq_mul_inv]; exact mulP ha (Field.IsOrdered.inv_pos_iff.mpr hb)

theorem Huu_neg (S : StepGeometry K) : S.Huu < 0 := by
  have hD3 : 0 < S.D^3 := by
    have e : S.D^3 = S.D^2*S.D := by grind
    rw [e]
    exact mulP (OrderedRing.sq_pos (Preorder.ne_of_gt S.D_pos)) S.D_pos
  have hp := divP (mulP (mulP (mulP (mulP (mulP (show (0:K)<9 by grind)
    S.charge_pos) (OrderedRing.sq_pos (Preorder.ne_of_gt S.sqrtA_pos))) S.x_pos)
    (Std.lt_trans S.x_pos S.ordered)) S.H_pos)
    (mulP (mulP (show (0:K)<4 by grind) S.volume_pos) hD3)
  unfold Huu
  simp only [Field.div_eq_mul_inv, Ring.neg_mul]
  rw [OrderedAdd.neg_lt_iff]; simpa [AddCommGroup.neg_zero, StepGeometry.a, Field.div_eq_mul_inv] using hp

theorem HuU_neg (S : StepGeometry K) : S.HuU < 0 := by
  have hp := divP (mulP (mulP (mulP (mulP (show (0:K)<9 by grind) S.charge_pos)
    S.sqrtA_pos) (Std.lt_trans S.x_pos S.ordered)) S.L_pos)
    (mulP (mulP (show (0:K)<8 by grind) S.volume_pos)
      (OrderedRing.sq_pos (Preorder.ne_of_gt S.D_pos)))
  simp only [HuU, Field.div_eq_mul_inv] at hp ⊢
  grind

theorem HuV_pos (S : StepGeometry K) : 0 < S.HuV := by
  apply divP
  · exact mulP (mulP (mulP (mulP (show (0:K)<9 by grind) S.charge_pos)
      S.sqrtA_pos) S.x_pos) S.L_pos
  · exact mulP (mulP (show (0:K)<8 by grind) S.volume_pos)
      (OrderedRing.sq_pos (Preorder.ne_of_gt S.D_pos))

/-- Schur complement from eliminating one interior pole. No direct U-V term:
the fixed six shell triangles each contain exactly one pole. -/
def mixed (S : StepGeometry K) : K := -(S.HuU*S.HuV)/S.Huu

theorem mixed_neg (S : StepGeometry K) : S.mixed < 0 := by
  have nu := S.HuU_neg
  have pv := S.HuV_pos
  have nw := S.Huu_neg
  have neg := OrderedRing.mul_neg_of_neg_of_pos nu pv
  have nip := Field.IsOrdered.inv_neg_iff.mpr nw
  have h : 0 < -(S.HuU*S.HuV) := by grind
  unfold mixed
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_neg_of_pos_of_neg h nip

/-- Formula after removing the pole. -/
def mixedClosed (S : StepGeometry K) : K :=
  -(9*S.charge*S.L^2)/(16*S.volume*S.D*S.H)

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
private theorem productCancel {a b d : K} (h : d ≠ 0) (e : a*d = b*d) : a = b := by
  have f := congrArg (· * d⁻¹) e
  simpa only [Semiring.mul_assoc, Field.mul_inv_cancel h, Semiring.mul_one] using f

theorem schur_mixed_formula (S : StepGeometry K) : S.mixed = S.mixedClosed := by
  let du := 4*S.volume*S.D^3
  let dm := 8*S.volume*S.D^2
  let dc := 16*S.volume*S.D*S.H
  have d2 := OrderedRing.sq_pos (Preorder.ne_of_gt S.D_pos)
  have d3 : 0 < S.D^3 := by
    have e : S.D^3=S.D^2*S.D := by grind
    rw [e]; exact mulP d2 S.D_pos
  have pu : 0 < du := mulP (mulP (by grind) S.volume_pos) d3
  have pm : 0 < dm := mulP (mulP (by grind) S.volume_pos) d2
  have pc : 0 < dc := mulP (mulP (mulP (by grind) S.volume_pos) S.D_pos) S.H_pos
  have ru : S.Huu*du = -(9*S.charge*S.a*S.x*S.y*S.H) :=
    Field.div_mul_cancel (Preorder.ne_of_gt pu)
  have rU : S.HuU*dm = -(9*S.charge*S.sqrtA*S.y*S.L) :=
    Field.div_mul_cancel (Preorder.ne_of_gt pm)
  have rV : S.HuV*dm = 9*S.charge*S.sqrtA*S.x*S.L :=
    Field.div_mul_cancel (Preorder.ne_of_gt pm)
  have rc : S.mixedClosed*dc = -(9*S.charge*S.L^2) :=
    Field.div_mul_cancel (Preorder.ne_of_gt pc)
  have equ : S.mixedClosed*S.Huu = -(S.HuU*S.HuV) := by
    apply productCancel (d := dc*du*dm*dm)
      (Preorder.ne_of_gt (mulP (mulP (mulP pc pu) pm) pm))
    calc
      _ = (S.mixedClosed*dc)*(S.Huu*du)*dm*dm := by grind
      _ = -(9*S.charge*S.L^2)*(-(9*S.charge*S.a*S.x*S.y*S.H))*dm*dm := by rw [rc,ru]
      _ = -((-(9*S.charge*S.sqrtA*S.y*S.L))*(9*S.charge*S.sqrtA*S.x*S.L))*dc*du := by
        unfold dm dc du StepGeometry.a; grind
      _ = _ := by rw [← rU, ← rV]; grind
  apply productCancel (Preorder.ne_of_lt S.Huu_neg)
  rw [equ]
  exact Field.div_mul_cancel (Preorder.ne_of_lt S.Huu_neg)

/-- The induced raw interval is positive; time refinement uses this, not
centroid time nor a trajectory of a material particle. -/
def tau (S : StepGeometry K) : K := -(1:K)/(S.x*S.y*S.mixed)

theorem tau_pos (S : StepGeometry K) : 0 < S.tau := by
  have hxy := mulP S.x_pos (Std.lt_trans S.x_pos S.ordered)
  have hm := OrderedRing.mul_neg_of_pos_of_neg hxy S.mixed_neg
  rw [tau, Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos_of_neg_of_neg OrderedRing.neg_one_lt_zero
    (Field.IsOrdered.inv_neg_iff.mpr hm)

/-- Algebraic wedge:step obtained from wedge:mixed. -/
theorem tau_closed (S : StepGeometry K) :
    S.tau = (16*S.volume*S.D*S.H)/(9*S.charge*S.x*S.y*S.L^2) := by
  let d := 16*S.volume*S.D*S.H
  let n := 9*S.charge*S.x*S.y*S.L^2
  have pd : 0<d := mulP (mulP (mulP (by grind) S.volume_pos) S.D_pos) S.H_pos
  have pn : 0<n := mulP (mulP (mulP (mulP (by grind) S.charge_pos) S.x_pos)
    (Std.lt_trans S.x_pos S.ordered)) (OrderedRing.sq_pos (Preorder.ne_of_gt S.L_pos))
  have hxy := mulP S.x_pos (Std.lt_trans S.x_pos S.ordered)
  have hm := OrderedRing.mul_neg_of_pos_of_neg hxy S.mixed_neg
  have hB : S.mixed*d = -(9*S.charge*S.L^2) := by
    rw [S.schur_mixed_formula]
    exact Field.div_mul_cancel (Preorder.ne_of_gt pd)
  change S.tau = d/n
  apply productCancel (d := S.x*S.y*S.mixed) (Preorder.ne_of_lt hm)
  have hd : (d/n)*n=d := Field.div_mul_cancel (Preorder.ne_of_gt pn)
  have he : (d/n)*(S.x*S.y*S.mixed)=-(1:K) := by
    rw [Field.div_eq_mul_inv] at hd
    have e : n⁻¹*n=1 := Field.inv_mul_cancel (Preorder.ne_of_gt pn)
    unfold n at e
    rw [Field.div_eq_mul_inv]
    grind
  rw [he]
  exact Field.div_mul_cancel (Preorder.ne_of_lt hm)

def poleForce (S : StepGeometry K) (δu mU mV : K) : K :=
  S.Huu*δu+S.HuU*mU+S.HuV*mV
def stationaryPole (S : StepGeometry K) (mU mV : K) : K :=
  -(S.HuU*mU+S.HuV*mV)/S.Huu

theorem unique_stationary_pole (S : StepGeometry K) (δu mU mV : K) :
    S.poleForce δu mU mV = 0 ↔ δu = S.stationaryPole mU mV := by
  have h := Field.mul_inv_cancel (Preorder.ne_of_lt S.Huu_neg)
  unfold poleForce stationaryPole
  rw [Field.div_eq_mul_inv]
  constructor
  · intro he
    have e := congrArg (· * (S.Huu)⁻¹) he
    grind
  · intro he
    rw [he]
    grind

end StepGeometry

#print axioms cut_coord_decomposition
#print axioms tip_rows_left_inverse
#print axioms balanced_source_is_invariant
#print axioms polar_q_constant
#print axioms StepGeometry.unique_stationary_pole
#print axioms StepGeometry.mixed_neg
#print axioms StepGeometry.schur_mixed_formula
#print axioms StepGeometry.tau_closed
end SAQG.Causal
