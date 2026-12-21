import Gravity.Section09ActualCorrectionProfileCofactor
import Gravity.Section09ActualCorrectionSmoothTenRows
import Gravity.Section09ActualCorrectionSmoothSecondForm
import Gravity.Section09ActualCorrectionRegisteredForward
import Gravity.Section09ActualCorrectionNativeCofactors
import Gravity.Section09ActualCorrectionMovingMarkOuter
/-! The regular set is computed from a current immersion and a transported
background normal frame. Directions may have vanishing parameter components. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 1200
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
open MaterialLinearExpression
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

structure Site (H : Type*) where
  p : ChartParameters
  X : H → MovingInput
  R : H → Fin 9 → Tangent
  d : Fin 4 → H

namespace Site
variable (L : Site H)

def F := movingLaboratory L.p ∘ L.X
def U := movingU L.p ∘ L.X
def I := movingInv L.p ∘ L.X
def N := nativeCorrectionProjectedProfile L.p L.X L.d L.R
def gram := actualMaterialGramArray L.p.κ L.F L.U L.I L.d
def nine (x : H) := actualMaterialNineNormalMatrix L.p.κ L.F L.U L.I x L.d (L.N x)
def C (x : H) := actualMaterialMissingArray L.p.κ L.F L.U L.I x L.d (L.N x)
def Γ := actualMaterialRaisedSymbols L.p.κ L.F L.U L.I L.d
def curl := actualMetricCurlDenominator L.d L.C L.Γ
def axial := actualMovingMarkAxialDet L.p L.X L.d
def decoder (x : H) := offsetDecodedMatrix L.p (L.X x)

structure Domain (x : H) : Prop where
  sx : ContDiffAt ℝ ∞ L.X x
  sr : ∀ j, ContDiffAt ℝ ∞ (fun y => L.R y j) x
  phys : ∀ j, skewTraceless (L.R x j).2
  chart : AnalyticFieldAt (movingLaboratory L.p) (movingU L.p) (movingInv L.p) (L.X x)
  mark : ContDiffAt ℝ ∞ (movingActualMark L.p) (actualMovingMarkJet L.X (L.d 3) x)

structure Regular (x : H) : Prop where
  gram : (L.gram x).det ≠ 0
  nine : (L.nine x).det ≠ 0
  cofactor : (L.C x).det ≠ 0
  decoder : (L.decoder x).det ≠ 0
  curl : L.curl x ≠ 0
  axial : L.axial x ≠ 0

variable {L} {q : H}
theorem Domain.fields (h : L.Domain q) : MaterialSmoothFieldAt L.F L.U L.I q :=
  ⟨fun i => ((h.chart.lab i).contDiffAt.of_le le_top).comp q h.sx,
    (h.chart.compact.contDiffAt.of_le le_top).comp q h.sx,
    (h.chart.inverse.contDiffAt.of_le le_top).comp q h.sx⟩


private theorem smoothGram (κ : ℝ) (F : H → Laboratory) (U I : H → M3)
    (d : Fin 4 → H) (q : H) (f : MaterialSmoothFieldAt F U I q) :
    MaterialSmoothRows (actualMaterialGramArray κ F U I d) q := by
  intro i j
  have a := material_smooth_target_pair κ (material_smooth_target_velocity f (d i))
    (material_smooth_target_velocity f (d j))
  simp only [actualMaterialGramArray, Matrix.of_apply, inducedGram]
  exact a

theorem Domain.smGram (h : L.Domain q) : MaterialSmoothRows L.gram q :=
  smoothGram L.p.κ L.F L.U L.I L.d q h.fields

private theorem projected {F : H → Laboratory} {U I : H → M3} (k : ℝ)
    (d : Fin 4 → H) (R : H → Tangent) (q : H) (aF : MaterialSmoothFieldAt F U I q)
    (hg : (actualMaterialGramArray k F U I d q).det ≠ 0)
    (hs : ContDiffAt ℝ ∞ R q) :
    ContDiffAt ℝ ∞ (fun x => nativeCorrectionNormalProjection k
      (fun i => targetVelocity F U I (d i) x) (R x)) q := by
  let V := fun x i => targetVelocity F U I (d i) x
  let B := fun x => nativeCorrectionTangentGram k (V x)
  have hV (i : Fin 4) : ContDiffAt ℝ ∞ (fun x => V x i) q :=
    (contDiffAt_pi.mpr (material_smooth_target_velocity aF (d i)).1).prodMk
      (material_smooth_target_velocity aF (d i)).2
  have B0 : B q = actualMaterialGramArray k F U I d q := by
    ext i k'
    simp only [B,nativeCorrectionTangentGram,actualMaterialGramArray,Matrix.of_apply,inducedGram,V]
    exact targetPair_symm k _ _
  have nk : (B q).det ≠ 0 := by rw [B0]; exact hg
  exact original_correction_projected_reference_profile_smooth k (V:=V) hV hs nk

theorem Domain.smN (h : L.Domain q) (hg : (L.gram q).det ≠ 0) (j : Fin 9) :
    ContDiffAt ℝ ∞ (fun x => L.N x j) q :=
  projected L.p.κ L.d (fun x => L.R x j) q h.fields hg (h.sr j)

theorem Domain.normal (_h : L.Domain q) (g : (L.gram q).det ≠ 0) :
    ∀ j i,targetPair L.p.κ (L.N q j) (targetVelocity L.F L.U L.I (L.d i) q) = 0 :=
  original_native_correction_physical_normals L.p.κ L.F L.U L.I L.d (L.R q) q g

private theorem smoothB (κ : ℝ) (F : H → Laboratory) (U I : H → M3)
    (d : Fin 4 → H) (N : H → Tangent) (q : H) (f : MaterialSmoothFieldAt F U I q)
    (hn : ContDiffAt ℝ ∞ N q) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun x=>actualMaterialNormalTensor κ F U I x d (N x) i j) q := by
  have sn : SmoothMaterialTangent N q := ⟨contDiffAt_pi.mp hn.fst,hn.snd⟩
  have a := material_smooth_target_pair κ sn (material_smooth_second_form f (d i) (d j))
  simp only [actualMaterialNormalTensor, Matrix.of_apply]
  exact contDiffAt_const.mul a

theorem Domain.smB (h : L.Domain q) (g : (L.gram q).det ≠ 0) (i j : Fin 4) (k : Fin 9) :
    ContDiffAt ℝ ∞ (fun x=>actualMaterialNormalTensor L.p.κ L.F L.U L.I x L.d (L.N x k) i j) q := by
  exact smoothB L.p.κ L.F L.U L.I L.d (fun x => L.N x k) q h.fields (h.smN g k) i j

theorem Domain.smNine (h : L.Domain q) (g : (L.gram q).det ≠ 0) : MaterialSmoothRows L.nine q :=
  fun i j => h.smB g (materialNineMetricPair i).1 (materialNineMetricPair i).2 j

theorem Domain.smC (h : L.Domain q) (g : (L.gram q).det ≠ 0) (n : (L.nine q).det ≠ 0) :
    MaterialSmoothRows L.C q := by
  let w := fun x=>actualMaterialMissingWeights L.p.κ L.F L.U L.I x L.d (L.N x)
  have hw (j : Fin 9) : ContDiffAt ℝ ∞ (fun x=>w x j) q := by
    change ContDiffAt ℝ ∞ (fun x=>-(∑ i,(actualMaterialNormalTensor L.p.κ L.F L.U L.I x L.d (L.N x i) 0 0)*
      ((L.nine x)⁻¹) i j)) q
    exact (ContDiffAt.sum (s:=Finset.univ)
      (fun i _=>(h.smB g 0 0 i).mul ((h.smNine g).inv n i j))).neg
  exact materialNineSymmetricCoefficients_smooth w q hw

end Site
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9
end
