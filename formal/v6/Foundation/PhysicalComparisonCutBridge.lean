import Foundation.PhysicalComparisonContact
import Foundation.CutFaceBalance

/-! Source §2 actual compatibility with the common cut. The exact
geometric and reference variations are separate additive terms, and
the actual diagonal Gauss constraint is related to unconstrained
independent tests by the existing gauge variation proof. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino
noncomputable section

theorem actualPhysicalComparisonTotal_firstVariation {R M : Type} [Fintype R] [Fintype M]
    (Sgeom Sref : ℝ→ℝ) (Sg Sr : ℝ) (sheet : R→ℝ→ℝ) (meeting : M→ℝ→ℝ)
    (a : R→ℝ) (j : M→ℝ)
    (hg : HasDerivAt Sgeom Sg 0) (hr : HasDerivAt Sref Sr 0)
    (hs : ∀ i,HasDerivAt (sheet i) (a i) 0) (hj : ∀ i,HasDerivAt (meeting i) (j i) 0) :
    HasDerivAt (fun s=>actualPhysicalComparisonTotal (Sgeom s) (Sref s) (fun i=>sheet i s)
      (fun i=>meeting i s)) (Sg+Sr+(∑ i,a i)+∑ i,j i) 0 := by
  have A := HasDerivAt.fun_sum (u := Finset.univ) (fun i _=>hs i)
  have J := HasDerivAt.fun_sum (u := Finset.univ) (fun i _=>hj i)
  exact ((hg.add hr).add A).add J

def actualCommonCutConstraints {Cut ι : Type} [Fintype ι]
    (tangent flux normal spatial : Cut→Prop) (owner : Cut→ι→DiagonalCutOwner)
    (weight : Cut→ι→ℝ) (endpoint : Cut→Mat3) : CutConstraints Cut :=
  ⟨tangent,flux,fun c=>finiteDiagonalSource (owner c) (weight c) (endpoint c)=0,normal,spatial⟩

theorem actualCommonCut_diagonalGauss_iff {Cut ι : Type} [Fintype ι]
    (tangent flux normal spatial : Cut→Prop) (owner : Cut→ι→DiagonalCutOwner)
    (weight : Cut→ι→ℝ) (endpoint : Cut→Mat3) (c : Cut)
    (hE : endpoint c∈su3SourceSpace) :
    (actualCommonCutConstraints tangent flux normal spatial owner weight endpoint).gauss c ↔
      ∀ H : Mat3,H∈su3SourceSpace→
      HasDerivAt (finiteDiagonalDensity (owner c) (weight c) (endpoint c) H) 0 0 :=
  (finiteDiagonal_gauss_iff (owner c) (weight c) (endpoint c) hE).symm

#print axioms actualPhysicalComparisonTotal_firstVariation
#print axioms actualCommonCut_diagonalGauss_iff
end
end SAQG.Foundation.WessZumino
