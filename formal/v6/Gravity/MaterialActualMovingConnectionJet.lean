import Gravity.MaterialActualMovingFrameCorrection
import Gravity.MaterialActualSmoothTest

/-! The moving mixed B_{ti} derivative from the actual laboratory and
compact Maurer--Cartan connection on the explicitly normalized launch.
The geometry conditions on the quiet rows remain genuine premises. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem jetBracketAdd (X Y Z : M3) : bracket X (Y+Z)=bracket X Y+bracket X Z := by
  unfold bracket
  rw [Matrix.mul_add,Matrix.add_mul]
  abel

private theorem jetBracketSMul (c : ℝ) (X Y : M3) : bracket X (c • Y)= c • bracket X Y := by
  unfold bracket
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_sub]

/-- The source target's genuine coordinate connection obeys the product
rule for a scalar-normalized seed launch. -/
theorem actual_material_connection_launch_product
    (U Uinv : H→M3) (X Y : H→Tangent) (m : H→ℝ) (ε : ℝ)
    (d q : H) (hX : DifferentiableMaterialTest X q) (hY : DifferentiableMaterialTest Y q)
    (hm : DifferentiableAt ℝ m q) :
    covariant U Uinv (fun x=>m x • X x+ε • Y x) d q=
      scalarPartial m d q • X q+m q • covariant U Uinv X d q+ε • covariant U Uinv Y d q := by
  apply Prod.ext
  · funext i
    have hd := (hm.hasFDerivAt.fun_mul (hX.1 i).hasFDerivAt).fun_add
      ((hY.1 i).hasFDerivAt.const_mul ε)
    change fderiv ℝ (fun x=>m x*(X x).1 i+ε*(Y x).1 i) q d =
      scalarPartial m d q*(X q).1 i+
        m q*fderiv ℝ (fun x=>(X x).1 i) q d+ε*fderiv ℝ (fun x=>(Y x).1 i) q d
    rw [hd.fderiv]
    change m q*fderiv ℝ (fun x=>(X x).1 i) q d+(X q).1 i*scalarPartial m d q+
      ε*fderiv ℝ (fun x=>(Y x).1 i) q d=_
    ring
  · let J := lieRate U Uinv d q
    let δX := fderiv ℝ (fun x=>(X x).2) q d
    let δY := fderiv ℝ (fun x=>(Y x).2) q d
    let dm := scalarPartial m d q
    have hd := (hm.hasFDerivAt.fun_smul hX.2.hasFDerivAt).fun_add
      (hY.2.hasFDerivAt.const_smul ε)
    have hp : fderiv ℝ (fun x=>m x • (X x).2+ε • (Y x).2) q d=
        m q • δX+dm • (X q).2+ε • δY := by
      exact congrArg (fun L : H→L[ℝ]M3=>L d) hd.fderiv
    change compactCovRate J (m q • (X q).2+ε • (Y q).2)
      (fderiv ℝ (fun x=>m x • (X x).2+ε • (Y x).2) q d) =
      dm • (X q).2+m q • compactCovRate J (X q).2 δX+ε • compactCovRate J (Y q).2 δY
    rw [hp]
    simp only [compactCovRate,jetBracketAdd,jetBracketSMul,smul_add,smul_smul]
    rw [mul_comm (1/2:ℝ) (m q),mul_comm (1/2:ℝ) ε]
    abel

/-- Exact controlled mixed normal readout of the actual synthesized
launch on the regular germ. This is the coefficient that must be
evaluated on the full-ring seed extensions, not a free symbolic matrix. -/
theorem original_actual_material_moving_connection_mixed_read
    (κ ε : ℝ) (U Uinv : H→M3) (X Y : H→Tangent) (E : Tangent)
    (d q : H) (hX : DifferentiableMaterialTest X q) (hY : DifferentiableMaterialTest Y q)
    (hPos : 0<1+ε^2*targetPair κ (Y q) (Y q))
    (ht : targetPair κ (X q) (X q)= -1) (he : targetPair κ E (X q)=0)
    (hEA : targetPair κ E (covariant U Uinv X d q)=0)
    (hXA : targetPair κ (X q) (covariant U Uinv X d q)=0)
    (hXZ : targetPair κ (X q) (covariant U Uinv Y d q)=0) :
    let m := fun x=>actualMaterialLaunchLapse κ ε (Y x)
    targetPair κ (actualCorrectedMovingNormal κ ε (X q) (Y q) E)
      (covariant U Uinv (fun x=>actualMaterialLaunchVelocity κ ε (X x) (Y x)) d q) =
      ε*(targetPair κ E (covariant U Uinv Y d q)-
        targetPair κ E (Y q)*scalarPartial m d q/m q) := by
  intro m
  have hm0 := (actual_target_pair_differentiable κ hY hY).const_mul (ε^2)
  have hm1 := (differentiableAt_const (1:ℝ)).add hm0
  have hm : DifferentiableAt ℝ m q :=
    hm1.sqrt hPos.ne'
  change targetPair κ (actualCorrectedMovingNormal κ ε (X q) (Y q) E)
    (covariant U Uinv (fun x=>m x • X x+ε • Y x) d q)=_
  rw [actual_material_connection_launch_product U Uinv X Y m ε d q hX hY hm]
  exact original_actual_corrected_mixed_row κ ε (scalarPartial m d q) (X q) (Y q) E
    (covariant U Uinv X d q) (covariant U Uinv Y d q) ht he hEA hXA hXZ

#print axioms actual_material_connection_launch_product
#print axioms original_actual_material_moving_connection_mixed_read
end SAQG.Sections.Gravity.MaterialGramConnection
