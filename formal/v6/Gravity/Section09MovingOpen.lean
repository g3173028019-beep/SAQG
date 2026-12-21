import Gravity.Section09MovingRegular
/-! A regular neighborhood for the moving metric, mark and their correction.
The open conditions are computed on the same map. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
namespace Site
variable {L : Site H} {q : H}

attribute [local irreducible] Matrix.det actualMaterialMissingArray actualMetricCurlDenominator

theorem Domain.smΓ (h : L.Domain q) (g : (L.gram q).det ≠ 0) (k i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun x=>L.Γ x k i j) q := by
  have first (l : Fin 4) :
      ContDiffAt ℝ ∞ (materialFirstKind L.p.κ L.F L.U L.I (L.d l) (L.d i) (L.d j)) q :=
    (((original_material_smooth_scalar_partial (h.smGram l j) (L.d i)).add
       (original_material_smooth_scalar_partial (h.smGram l i) (L.d j))).sub
       (original_material_smooth_scalar_partial (h.smGram i j) (L.d l))).div_const 2
  exact ContDiffAt.sum (s:=Finset.univ) (fun l _ => (h.smGram.inv g l k).mul (first l))

theorem Domain.smCurl (h : L.Domain q) (g : (L.gram q).det ≠ 0) (n : (L.nine q).det ≠ 0)
    (c : (L.C q).det ≠ 0) : ContDiffAt ℝ ∞ L.curl q := by
  let Ω := actualMaterialDensityOmega L.d L.C L.Γ
  have ho := original_actual_smooth_material_density_Omega L.d L.C L.Γ q (h.smC g n) c (h.smΓ g)
  have A (j : Fin 3) : ContDiffAt ℝ ∞
      (materialActualCurl (L.d 0) (L.d j.succ) (fun x=>Ω x 0) (fun x=>Ω x j.succ)) q :=
    (original_material_smooth_scalar_partial (ho j.succ) (L.d 0)).sub
      (original_material_smooth_scalar_partial (ho 0) (L.d j.succ))
  unfold curl actualMetricCurlDenominator materialCurlSquare
  exact ContDiffAt.sum (s:=Finset.univ) (fun i _=>(A i).pow 2)

theorem Domain.smD (h : L.Domain q) : MaterialSmoothRows L.decoder q :=
  fun i j => (original_actual_decoder_matrix_smooth L.p (L.X q) h.chart i j).comp q h.sx

theorem Domain.smX (h : L.Domain q) (j : Fin 4) :
    ContDiffAt ℝ ∞ (fun x=>fderiv ℝ L.X x (L.d j)) q :=
  (h.sx.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem Domain.smJet (h : L.Domain q) :
    ContDiffAt ℝ ∞ (actualMovingMarkJet L.X (L.d 3)) q := h.sx.prodMk (h.smX 3)

theorem Domain.smP (h : L.Domain q) :
    ContDiffAt ℝ ∞ (actualMovingMarkP L.p L.X (L.d 3)) q := by
  have D := (h.mark.fderiv_right (by simp : (∞:ℕ∞ω)+1≤∞)).comp q h.smJet
  exact D.clm_comp contDiffAt_const

theorem Domain.smS (h : L.Domain q) :
    ContDiffAt ℝ ∞ (actualMovingMarkS L.p L.X (L.d 3)) q := by
  have D := (h.mark.fderiv_right (by simp : (∞:ℕ∞ω)+1≤∞)).comp q h.smJet
  exact D.clm_comp contDiffAt_const

theorem Domain.smQ (h : L.Domain q) :
    ContDiffAt ℝ ∞ (actualMovingMarkQ L.p L.X (L.d 3)) q :=
  h.smS.sub ((h.smP.fderiv_right (by simp)).clm_apply contDiffAt_const)

theorem Domain.smAxial (h : L.Domain q) : ContDiffAt ℝ ∞ L.axial q :=
  ((h.smP.clm_apply (h.smX 0)).mul (h.smQ.clm_apply (h.smX 2))).sub
    ((h.smP.clm_apply (h.smX 2)).mul (h.smQ.clm_apply (h.smX 0)))

theorem Regular.persist (r : L.Regular q) (h : L.Domain q) : ∀ᶠ x in 𝓝 q, L.Regular x := by
  filter_upwards [h.smGram.det.continuousAt.eventually_ne r.gram,
    (h.smNine r.gram).det.continuousAt.eventually_ne r.nine,
    (h.smC r.gram r.nine).det.continuousAt.eventually_ne r.cofactor,
    h.smD.det.continuousAt.eventually_ne r.decoder,
    (h.smCurl r.gram r.nine r.cofactor).continuousAt.eventually_ne r.curl,
    h.smAxial.continuousAt.eventually_ne r.axial] with x a b c d e f
  exact ⟨a,b,c,d,e,f⟩

theorem open_regular {O : Set H} (o : IsOpen O) (dom : ∀ x∈O, L.Domain x) :
    IsOpen (O ∩ {x | L.Regular x}) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,h⟩
  exact inter_mem (o.mem_nhds hx) (Regular.persist h (dom x hx))

#print axioms Regular.persist
#print axioms open_regular
end Site
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9
end
