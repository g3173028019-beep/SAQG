import Foundation.Microgeometry
import Quantum.ArmReflection

set_option autoImplicit false
namespace SAQG.Quantum

open SAQG.Foundation
open Lean.Grind
attribute [local instance] Lean.Grind.Semiring.natCast

/-- The arm labels enumerate distinct actual endpoints of one prepared meeting. -/
structure RegisteredJunction
    {Point Frame Width Area : Type} {ribbons contacts arms : Nat}
    (network : RibbonNetwork Point Frame Width Area ribbons contacts) where
  hub : Fin contacts
  endAt : Fin arms → EndId ribbons
  distinct : ∀ i j, endAt i = endAt j → i = j
  incidence : ∀ i, network.atMeeting (endAt i).1 (endAt i).2 = some hub

theorem RegisteredJunction.same_center
    {Point Frame Width Area : Type} {ribbons contacts arms : Nat}
    {network : RibbonNetwork Point Frame Width Area ribbons contacts}
    (j : RegisteredJunction (arms := arms) network) (h : network.Registered) (i : Fin arms) :
    network.endPoint (j.endAt i).1 (j.endAt i).2 = network.meetingPoint j.hub ∧
    network.endFrame (j.endAt i).1 (j.endAt i).2 = network.meetingFrame j.hub :=
  h _ _ _ (j.incidence i)

/-- On a crossing eigenspace the projectors are literal joint channels. -/
inductive ReturnSign where | plus | minus
  deriving DecidableEq, Repr

structure LoadChannel where
  A : Bool
  B : Bool
  deriving DecidableEq, Repr

def channel (s : EndSide) (r : ReturnSign) : LoadChannel :=
  let first := match s with | .start => false | .finish => true
  ⟨first, match r with | .plus => first | .minus => !first⟩

def boolScalar {R : Type} [CommRing R] (b : Bool) : R := if b then 1 else 0

def channelSquaredLoad {R : Type} [CommRing R] (L : SquaredLoads R) (c : LoadChannel) : R :=
  L.x + boolScalar c.A * L.a + boolScalar c.B * L.b

theorem joint_channels {R : Type} [CommRing R] (L : SquaredLoads R) :
    channelSquaredLoad L (channel .start .plus) = L.x ∧
    channelSquaredLoad L (channel .finish .plus) = L.x + L.a + L.b ∧
    channelSquaredLoad L (channel .start .minus) = L.x + L.b ∧
    channelSquaredLoad L (channel .finish .minus) = L.x + L.a := by
  simp [channelSquaredLoad, channel, boolScalar] <;> grind

def signedMassLoad {R : Type} [CommRing R] (X A B : R) (c : LoadChannel) : R :=
  X*X + (boolScalar c.A * A)*(boolScalar c.A * A) + (boolScalar c.B * B)*(boolScalar c.B * B)

theorem signedMassLoad_matches {R : Type} [CommRing R] (L : SquaredLoads R) (X A B : R)
    (hx : L.x = X*X) (ha : L.a = A*A) (hb : L.b = B*B) (c : LoadChannel) :
    signedMassLoad X A B c = channelSquaredLoad L c := by
  cases c with
  | mk a b => cases a <;> cases b <;>
      simp [signedMassLoad, channelSquaredLoad, boolScalar, hx, ha, hb] <;> grind

/-- The two spectral projectors from org:ports: the second-side sign
flips only on the minus-return sector. -/
def sideSigns {R : Type} [CommRing R] (s : EndSide) (r : ReturnSign) : R × R :=
  (s.sign, match r with | .plus => s.sign | .minus => -s.sign)

theorem side_projector_eigenvalues {R : Type} [CommRing R] (d : R) (hd : d*2 = 1)
    (s : EndSide) (r : ReturnSign) :
    (d*(1+(sideSigns s r : R × R).1), d*(1+(sideSigns s r : R × R).2)) =
      (boolScalar (channel s r).A, boolScalar (channel s r).B) := by
  cases s <;> cases r <;> simp [sideSigns, EndSide.sign, channel, boolScalar] <;> grind

theorem side_projectors_commute_idempotent {R : Type} [CommRing R] (c : LoadChannel) (w : R) :
    boolScalar c.A * (boolScalar c.B * w) = boolScalar c.B * (boolScalar c.A * w) ∧
    boolScalar c.A * (boolScalar c.A * w) = boolScalar c.A * w ∧
    boolScalar c.B * (boolScalar c.B * w) = boolScalar c.B * w := by
  cases c with | mk a b => cases a <;> cases b <;> simp [boolScalar] <;> grind

/-- Number of species from the two-dimensional fermion Fock occupancy
when the vacuum is the assumed spinor doublet. The representation, not
this count, distinguishes the scalar and triplet. -/
def occupancyMultiplicity : Fin 3 → Nat
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 4
  | ⟨_, _⟩ => 2

structure SpinCounts where
  scalar : Int
  proca : Int
  dirac : Int

/-- One uniform fermionic mode, arm-diagonal singlet/triplet, and the
remaining p−1 Dirac modes, assuming p≥1 as required physically. -/
def species (p : Nat) (r : ReturnSign) : SpinCounts :=
  match r with | .plus => ⟨p,0,1⟩ | .minus => ⟨0,p,(p : Int)-1⟩

def flatSupertrace (t : SpinCounts) : Int := t.scalar + 3*t.proca - 4*t.dirac
/-- Six times the minimal transport coefficient of the source table. -/
def sixCurvatureWeights (t : SpinCounts) : Int := t.scalar - 3*t.proca + 2*t.dirac

theorem signed_return_table (p : Nat) :
    flatSupertrace (species p .plus) = (p : Int)-4 ∧
    flatSupertrace (species p .minus) = 4-(p : Int) := by
  simp [flatSupertrace, species] <;> omega

theorem flat_polewise_cancellation (p : Nat) :
    (flatSupertrace (species p .plus) = 0 ∧ flatSupertrace (species p .minus) = 0) ↔
      p = 4 := by
  obtain ⟨hp, hm⟩ := signed_return_table p
  rw [hp, hm]; omega

theorem four_arm_curvature :
    sixCurvatureWeights (species 4 .plus) = 6 ∧
    sixCurvatureWeights (species 4 .minus) = -6 := by decide

/-- For a nonzero load product the prescribed mixed coefficient vanishes
for exactly four arms. A cutoff renormalization with independent ab work
is not being assumed. -/
theorem four_arm_mixed_coefficient (p : Nat) (a b : Int) (hn : a*b ≠ 0) :
    flatSupertrace (species p .plus)* (a*b) = 0 ↔ p = 4 := by
  rw [(signed_return_table p).1]
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with hp | hz
    · omega
    · exact False.elim (hn hz)
  · intro h
    subst p
    simp

/-- Input condition of the ordinary massive vector multiplet: every vector
in the row requires at least one scalar partner at the same pole. -/
def scalarPartner (t : SpinCounts) : Prop := 0 < t.proca → 0 < t.scalar

theorem loaded_row_no_ordinary_scalar_partner (p : Nat) (hp : 0 < p) :
    ¬ scalarPartner (species p .minus) := by
  simp [scalarPartner, species]
  omega

/-- Eliminate the two-dimensional one-form constraint. Nonzero scalar
and one-form spectra coincide after multiplicity correction; these are
exact harmonic multiplicities, not flat propagating degrees. -/
def harmonicMismatch (b0 b1 : Int) : Int := b1-2*b0
theorem harmonicMismatch_euler (b0 b1 b2 : Int) (h : b2 = b0) :
    harmonicMismatch b0 b1 = -(b0-b1+b2) := by simp [harmonicMismatch, h]; omega

end SAQG.Quantum
