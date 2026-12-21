import ReferenceCut
import Quiet9SpatialLab
import Rank9Base

/-! §9. A carried radial column at the actual initial meridian.
The boost compensation may be arbitrary. The temporal amplitude does
not enter the first spatial derivative of its tangency error. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.Quiet9.ReferenceVisit
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 1400
set_option autoImplicit false
attribute [local irreducible] movingLaboratory movingU movingInv

def carry (p : ChartParameters) (y c : ℝ) : Tangent :=
  (![c*Real.cosh p.η,0,c*Real.sinh p.η,Real.cos y,Real.sin y],0)

def meridian (p : ChartParameters) (y x : ℝ) : Tangent :=
  targetVelocity (movingLaboratory p) (movingU p) (movingInv p) d1 (grid x 0 y)

def residual (p : ChartParameters) (y c x : ℝ) : ℝ :=
  targetPair p.κ (carry p y c) (meridian p y x)

private theorem reduce_pair (p : ChartParameters) (y c : ℝ) (W : Tangent) :
    targetPair p.κ (carry p y c) W =
      -(c*Real.cosh p.η*W.1 0) + c*Real.sinh p.η*W.1 2 +
       Real.cos y*W.1 3 + Real.sin y*W.1 4 := by
  simp [carry,targetPair,laboratoryPair,pair]

theorem radial_anchor (p : ChartParameters) (y c : ℝ)
    (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) : residual p y c 0 = 0 := by
  rw [residual,reduce_pair]
  have a : (meridian p y 0).1 = xLab p y 0 := (x_rate p y hd hh).self_of_nhds
  rw [a]
  simp [xLab,xPhase,xPhase1,B₁,S₁]
  ring

theorem radial_meridian_derivative (p : ChartParameters) (y c : ℝ)
    (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    HasDerivAt (residual p y c) (-1/(2 * B p.S0 p.d 0)) 0 := by
  have h := analytic_z p y 0 hd hh
  have v := targetVelocity_analytic h.lab h.compact h.inverse d1
  have a (i : Fin 5) :
      HasDerivAt (fun x => (meridian p y x).1 i) ((form p y d1 d1).1 i) 0 :=
    (v.1 i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (dx 0 y) rfl
  have r := ((((a 0).const_mul (c*Real.cosh p.η)).neg.fun_add
    ((a 2).const_mul (c*Real.sinh p.η))).fun_add
    ((a 3).const_mul (Real.cos y))).fun_add ((a 4).const_mul (Real.sin y))
  have e : targetPair p.κ (carry p y c) (form p y d1 d1) = -1/(2 * B p.S0 p.d 0) := by
    rw [reduce_pair,lab_xx p y hd hh]
    change -(c*Real.cosh p.η*(Real.sinh p.η * (-p.a*F2 p))) +
       c*Real.sinh p.η*(Real.cosh p.η * (-p.a*F2 p)) +
       Real.cos y*(-1/(2*B p.S0 p.d 0)*Real.cos y) +
       Real.sin y*(-1/(2*B p.S0 p.d 0)*Real.sin y) = _
    convert congrArg (fun t : ℝ => -1/(2*B p.S0 p.d 0) * t)
      (Real.sin_sq_add_cos_sq y) using 1 <;> ring
  rw [←e,reduce_pair]
  unfold residual
  simp_rw [reduce_pair]
  exact r

/-- Germ-level obstruction, not a failure of the rank at the circle. -/
theorem no_radial_normal_germ (p : ChartParameters) (y c : ℝ)
    (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    ¬ (∀ᶠ x in 𝓝 (0:ℝ), residual p y c x = 0) := by
  intro h
  have d := radial_meridian_derivative p y c hd hh
  have E := d.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq h)
  have hp : 0 < B p.S0 p.d 0 := by
    unfold B
    apply Real.sqrt_pos.mpr
    simpa [S] using hh
  exact (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero two_ne_zero hp.ne')) E

theorem no_radial_fixed_projection (p : ChartParameters) (y c : ℝ)
    (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) (V : ℝ → Fin 4 → Tangent) :
    ¬ (∀ᶠ x in 𝓝 (0:ℝ), V x 1 = meridian p y x ∧
      (nativeCorrectionTangentGram p.κ (V x)).det ≠ 0 ∧
      nativeCorrectionNormalProjection p.κ (V x) (carry p y c) = carry p y c) := by
  intro h
  apply no_radial_normal_germ p y c hd hh
  filter_upwards [h] with x hx
  have e := original_native_correction_projection_is_normal p.κ (V x) (carry p y c) hx.2.1 1
  rw [hx.1,hx.2.2] at e
  exact e


open SAQG.Quantum.MaterialTwelveRows (nativeNormalBasis meridianVector)
open SAQG.Sections.Gravity.MaterialGramProjection

theorem actual_first_column (p : ChartParameters) (y e : ℝ) (Y : Tangent) :
    actualCorrectedMovingNormal p.κ e ((![Real.cosh p.η,0,Real.sinh p.η,0,0],0):Tangent)
       Y (rankNormal p y 0) =
     carry p y (e * targetPair p.κ (rankNormal p y 0) Y / actualMaterialLaunchLapse p.κ e Y) := by
  unfold actualCorrectedMovingNormal
  generalize e * targetPair p.κ (rankNormal p y 0) Y / actualMaterialLaunchLapse p.κ e Y = c
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [carry,rankNormal,nativeNormalBasis,meridianVector,quietNativeToActual,
      boostedTime,boostedLong]
  · simp [carry,rankNormal,nativeNormalBasis,meridianVector,quietNativeToActual]

/-- For -dt²+dx²+dz²+S²dy², the x component of the contracted
connection is -S S' C^{yy}. Keep its first derivative even at S'=0. -/
def radialSymbol (s x : ℝ) : ℝ := -(S s x * S₁ s x)

theorem radial_symbol_derivative (s : ℝ) (hs : s ≠ 0) :
    HasDerivAt (radialSymbol s) (1/2) 0 := by
  have h : HasDerivAt (S₁ s) (-2/(4*s)) 0 := by
    simpa only [id_eq, mul_one] using!
      ((((hasDerivAt_id (0:ℝ)).const_mul 2).neg).div_const (4*s))
  have k := ((S_hasDeriv s 0).fun_mul h).neg
  have z : -(S₁ s 0 * S₁ s 0 + S s 0 * (-2/(4*s))) = 1/2 := by
    simp only [S,S₁,mul_zero,neg_zero,zero_div,zero_pow (by decide : (2:ℕ)≠0),sub_zero,zero_add]
    field_simp
    ring
  rw [z] at k
  exact k

theorem radial_defect_coefficient (p : ChartParameters) (y c : ℝ)
    (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    Tendsto (fun x => residual p y c x * radialSymbol p.S0 x / x^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (-1/(4*B p.S0 p.d 0))) := by
  have hs : p.S0 ≠ 0 := by
    intro h
    rw [h] at hh
    nlinarith [sq_nonneg p.d]
  have h := (radial_meridian_derivative p y c hd hh).tendsto_slope.mul
    (radial_symbol_derivative p.S0 hs).tendsto_slope
  have e : -1/(2*B p.S0 p.d 0) * (1/2) = -1/(4*B p.S0 p.d 0) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [e] at h
  apply h.congr'
  apply Eventually.of_forall
  intro x
  have z : radialSymbol p.S0 0 = 0 := by simp [radialSymbol,S₁]
  simp [slope,radial_anchor p y c hd hh,z,div_eq_mul_inv]
  ring

#print axioms actual_first_column
#print axioms radial_symbol_derivative
#print axioms radial_defect_coefficient
#print axioms radial_anchor
#print axioms radial_meridian_derivative
#print axioms no_radial_normal_germ
#print axioms no_radial_fixed_projection
end
end SAQG.Sections.Gravity.MaterialGramConnection.Quiet9.ReferenceVisit
