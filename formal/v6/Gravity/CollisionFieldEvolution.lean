import Gravity.CollisionRectangle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Original §28 field identity in the actual scalar branch. Functions and
strict jet predicates are evaluated on the two-dimensional incoming-cut
domain. The source action premises are kept separate from the deductions;
no mixed identity or clock readout is postulated as an extra field law. -/
namespace SAQG.Sections.Gravity.Collision
open Set MeasureTheory Filter
open scoped Interval Topology
noncomputable section

def clockPrimitive (Z Xp : ℝ→ℝ) (r : ℝ) : ℝ :=
  ∫ s in (1:ℝ)..r,Z s/Xp s

def clockWeight (Z Xp : ℝ→ℝ) (r : ℝ) : ℝ := Z r/(Xp r)^2

theorem actual_clock_primitive_derivative (Z Xp : ℝ→ℝ)
    (C : ContinuousOn Z (Ioi 0)) (D : ContinuousOn Xp (Ioi 0))
    (P : ∀ x>0,0<Xp x) (r : ℝ) (R : 0<r) :
    HasDerivAt (clockPrimitive Z Xp) (Z r/Xp r) r := by
  have V : ContinuousOn (fun s=>Z s/Xp s) (Ioi 0) :=
    C.div D (fun x X=>(P x X).ne')
  have L : [[(1:ℝ),r]]⊆Ioi (0:ℝ) := by
    intro x X
    exact (lt_min (by norm_num) R).trans_le X.1
  have I : IntervalIntegrable (fun s=>Z s/Xp s) volume 1 r :=
    (V.mono L).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right I
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi V r R)
    ((V r R).continuousAt (Ioi_mem_nhds R))

/-- Genuine derivatives at fixed u of the u-charge derivative. -/
theorem actual_charge_mixed_local
    (Xp r ru : ℝ→ℝ) (v rv ruv xpp : ℝ)
    (DR : HasDerivAt r rv v) (DU : HasDerivAt ru ruv v)
    (DX : HasDerivAt Xp xpp (r v)) :
    HasDerivAt (fun t=>Xp (r t)*ru t) (Xp (r v)*ruv+xpp*rv*ru v) v := by
  have T := (DX.comp v DR).mul DU
  change HasDerivAt (fun t=>Xp (r t)*ru t) _ v at T
  simpa only [Function.comp_apply,add_comm] using T

theorem actual_beacon_mixed_local
    (Xp Z r ru σu : ℝ→ℝ) (v rv ruv σuv xpp zp : ℝ)
    (DR : HasDerivAt r rv v) (DU : HasDerivAt ru ruv v) (DS : HasDerivAt σu σuv v)
    (DX : HasDerivAt Xp xpp (r v)) (DZ : HasDerivAt Z zp (r v))
    (X : 0<Xp (r v))
    (E : 2*Xp (r v)*σuv+2*Z (r v)*ruv+zp*rv*ru v=0) :
    HasDerivAt (fun t=>2*σu t+(Z (r t)/Xp (r t))*ru t)
      (-(clockWeight Z Xp (r v))*(Xp (r v)*ruv+xpp*rv*ru v)) v := by
  have K := (DZ.comp v DR).div (DX.comp v DR) X.ne'
  have B := (DS.const_mul 2).add (K.mul DU)
  convert B using 1
  · funext t
    rfl
  · simp only [Pi.div_apply,Function.comp_apply]
    unfold clockWeight
    calc
      _ = (-(Z (r v)/(Xp (r v))^2)*(Xp (r v)*ruv+xpp*rv*ru v))+
          (2*Xp (r v)*σuv+2*Z (r v)*ruv+zp*rv*ru v)/Xp (r v) := by rw [E,zero_div,add_zero]
      _ = _ := by field_simp [X.ne']; ring

/-- Actual regular field history in a physical incoming cut chart. The
coefficients are r-independent on the held slice except through their
printed dependence on that physical area r. -/
structure CutJet where
  r : ℝ→ℝ→ℝ
  σ : ℝ→ℝ→ℝ
  ru : ℝ→ℝ→ℝ
  rv : ℝ→ℝ→ℝ
  ruv : ℝ→ℝ→ℝ
  σu : ℝ→ℝ→ℝ
  σuv : ℝ→ℝ→ℝ

structure CutJet.RegularOn (K : CutJet) (R : CutRectangle) : Prop where
  area : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,0<K.r u v
  r_u : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,HasDerivAt (fun s=>K.r s v) (K.ru u v) u
  r_v : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,HasDerivAt (K.r u) (K.rv u v) v
  ru_v : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,HasDerivAt (K.ru u) (K.ruv u v) v
  sigma_u : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,HasDerivAt (fun s=>K.σ s v) (K.σu u v) u
  sigmau_v : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,HasDerivAt (K.σu u) (K.σuv u v) v

structure ClockLaw where
  X : ℝ→ℝ
  Xp : ℝ→ℝ
  Xpp : ℝ→ℝ
  Z : ℝ→ℝ
  Zp : ℝ→ℝ
  dx : ∀ x>0,HasDerivAt X (Xp x) x
  dxp : ∀ x>0,HasDerivAt Xp (Xpp x) x
  dz : ∀ x>0,HasDerivAt Z (Zp x) x
  xp_pos : ∀ x>0,0<Xp x

def ClockLaw.charge (G : ClockLaw) (K : CutJet) : ℝ→ℝ→ℝ :=
  fun u v=>G.X (K.r u v)
def ClockLaw.chargeU (G : ClockLaw) (K : CutJet) : ℝ→ℝ→ℝ :=
  fun u v=>G.Xp (K.r u v)*K.ru u v
def ClockLaw.mixedCharge (G : ClockLaw) (K : CutJet) : ℝ→ℝ→ℝ :=
  fun u v=>G.Xp (K.r u v)*K.ruv u v+G.Xpp (K.r u v)*K.rv u v*K.ru u v
def ClockLaw.beaconField (G : ClockLaw) (K : CutJet) : ℝ→ℝ→ℝ :=
  fun u v=>2*K.σ u v+clockPrimitive G.Z G.Xp (K.r u v)
def ClockLaw.beaconFieldU (G : ClockLaw) (K : CutJet) : ℝ→ℝ→ℝ :=
  fun u v=>2*K.σu u v+(G.Z (K.r u v)/G.Xp (K.r u v))*K.ru u v

/-- Two field equations after varying the orbit metric and area independently.
U is set to zero in this original clock comparison only; the standalone
signed memory theorem still permits uncompensated potentials. -/
def ClockLaw.holdsOnHeldZeroPotential (G : ClockLaw) (K : CutJet) (R : CutRectangle)
    (J : ℝ→ℝ→ℝ) : Prop :=
  ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v0 R.v1,
    G.mixedCharge K u v=J u v/2 ∧
    2*G.Xp (K.r u v)*K.σuv u v+2*G.Z (K.r u v)*K.ruv u v+
      G.Zp (K.r u v)*K.rv u v*K.ru u v=0

theorem original_held_charge_jet (G : ClockLaw) (K : CutJet) (R : CutRectangle)
    (J : ℝ→ℝ→ℝ) (P : K.RegularOn R) (E : G.holdsOnHeldZeroPotential K R J)
    (I : ∀ u∈Icc R.u0 R.u1,IntervalIntegrable (fun v=>J u v/2) volume R.v0 R.v1)
    (B : IntervalIntegrable (fun u=>G.chargeU K u R.v1-G.chargeU K u R.v0)
      volume R.u0 R.u1) :
    MixedJet R (G.charge K) (G.chargeU K) (fun u v=>J u v/2) := by
  refine ⟨?_,?_,I,B⟩
  · intro u U v V
    have T := (G.dx _ (P.area u U v V)).comp u (P.r_u u U v V)
    change HasDerivAt (fun s=>G.X (K.r s v)) _ u at T
    exact T
  · intro u U v V
    rw [←(E u U v V).1]
    exact actual_charge_mixed_local G.Xp (K.r u) (K.ru u) v (K.rv u v) (K.ruv u v)
      (G.Xpp (K.r u v)) (P.r_v u U v V) (P.ru_v u U v V) (G.dxp _ (P.area u U v V))

theorem original_held_beacon_jet (G : ClockLaw) (K : CutJet) (R : CutRectangle)
    (J : ℝ→ℝ→ℝ) (P : K.RegularOn R) (E : G.holdsOnHeldZeroPotential K R J)
    (I : ∀ u∈Icc R.u0 R.u1,IntervalIntegrable
      (fun v=> -(clockWeight G.Z G.Xp (K.r u v)*J u v)/2) volume R.v0 R.v1)
    (B : IntervalIntegrable (fun u=>G.beaconFieldU K u R.v1-G.beaconFieldU K u R.v0)
      volume R.u0 R.u1) :
    MixedJet R (G.beaconField K) (G.beaconFieldU K)
      (fun u v=> -(clockWeight G.Z G.Xp (K.r u v)*J u v)/2) := by
  refine ⟨?_,?_,I,B⟩
  · intro u U v V
    have CX : ContinuousOn G.Xp (Ioi 0) := fun x X=>(G.dxp x X).continuousAt.continuousWithinAt
    have CZ : ContinuousOn G.Z (Ioi 0) := fun x X=>(G.dz x X).continuousAt.continuousWithinAt
    have R' := actual_clock_primitive_derivative G.Z G.Xp CZ CX G.xp_pos _ (P.area u U v V)
    have T := ((P.sigma_u u U v V).const_mul 2).add (R'.comp u (P.r_u u U v V))
    change HasDerivAt (fun s=>2*K.σ s v+clockPrimitive G.Z G.Xp (K.r s v)) _ u at T
    simpa only [ClockLaw.beaconField,ClockLaw.beaconFieldU,mul_comm] using T
  · intro u U v V
    have T := actual_beacon_mixed_local G.Xp G.Z (K.r u) (K.ru u) (K.σu u) v
      (K.rv u v) (K.ruv u v) (K.σuv u v) (G.Xpp (K.r u v)) (G.Zp (K.r u v))
      (P.r_v u U v V) (P.ru_v u U v V) (P.sigmau_v u U v V)
      (G.dxp _ (P.area u U v V)) (G.dz _ (P.area u U v V))
      (G.xp_pos _ (P.area u U v V)) (E u U v V).2
    change HasDerivAt (G.beaconFieldU K u)
      (-(clockWeight G.Z G.Xp (K.r u v))*(G.mixedCharge K u v)) v at T
    rw [(E u U v V).1] at T
    convert T using 1
    ring

#print axioms actual_clock_primitive_derivative
#print axioms actual_beacon_mixed_local
#print axioms original_held_charge_jet
#print axioms original_held_beacon_jet
end
end SAQG.Sections.Gravity.Collision
