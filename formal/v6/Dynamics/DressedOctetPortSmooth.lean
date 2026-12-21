import Dynamics.DressedOctetAnalytic
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Analysis.Analytic.Linear

/-! The literal physical column is analytic in the three signed load
coordinates, including zero, by the positive-root controls and finite
rectangular multiplication. The proof does not move an eigenframe. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

private def dressedRectMul {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    [DecidableEq m] [DecidableEq n] [DecidableEq o] :
    Matrix m n ℝ →L[ℝ] Matrix n o ℝ →L[ℝ] Matrix m o ℝ :=
  (show Matrix m n ℝ →ₗ[ℝ] Matrix n o ℝ →L[ℝ] Matrix m o ℝ from
    { toFun := fun A => (mulLinearMap ℝ A).toContinuousLinearMap
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro C
        change (A+B)*C=A*C+B*C
        exact Matrix.add_mul _ _ _
      map_smul' := by
        intro s A
        apply ContinuousLinearMap.ext
        intro C
        change (s • A)*C=s • (A*C)
        exact Matrix.smul_mul _ _ _ }).toContinuousLinearMap

private theorem dressed_analytic_rect_mul {E m n o : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m] [Fintype n] [Fintype o]
    [DecidableEq m] [DecidableEq n] [DecidableEq o]
    (F : E→Matrix m n ℝ) (G : E→Matrix n o ℝ) (z : E)
    (hF : AnalyticAt ℝ F z) (hG : AnalyticAt ℝ G z) :
    AnalyticAt ℝ (fun t => F t*G t) z := by
  let L : Matrix m n ℝ →L[ℝ] Matrix n o ℝ →L[ℝ] Matrix m o ℝ := dressedRectMul
  change AnalyticAt ℝ (fun t => L (F t) (G t)) z
  exact (L.analyticAt_bilinear (F z,G z)).comp₂ hF hG

theorem actual_octet_dressed_port_analytic_in_signed_settings
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : SpectralPort ι) (x a b : E→ℝ) (z : E)
    (hx : AnalyticAt ℝ x z) (ha : AnalyticAt ℝ a z) (hb : AnalyticAt ℝ b z) :
    AnalyticAt ℝ (fun t => actualDressedOctetPort S (x t) (a t) (b t)) z := by
  let J : Matrix Copy Copy ℝ := G0
  let U : Matrix (ι×Copy) Copy ℝ := contactEmbed S.column
  let R := fun t => actualDressedOctetGramRoot S (x t) (a t) (b t)
  let Q := fun t => actualDressedOctetSign S (x t) (a t) (b t)
  obtain ⟨_,hq,hr⟩ := actual_octet_controls_analytic_in_signed_settings S x a b z hx ha hb
  have hqu : AnalyticAt ℝ (fun t => Q t*U) z :=
    dressed_analytic_rect_mul _ _ z hq analyticAt_const
  have hquj : AnalyticAt ℝ (fun t => Q t*U*J) z :=
    dressed_analytic_rect_mul _ _ z hqu analyticAt_const
  have hS : AnalyticAt ℝ (fun t => sameSignInput (Q t) U J) z :=
    (analyticAt_const (v:=(1/2:ℝ))).smul (analyticAt_const (v:=U) |>.add hquj)
  exact dressed_analytic_rect_mul _ _ z hr hS

#print axioms actual_octet_dressed_port_analytic_in_signed_settings
end SAQG.Full.Dynamics
