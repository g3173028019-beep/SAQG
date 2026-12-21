import Gravity.Section09MovingOpen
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

/-- Every public result below is evaluated using the current registration. -/
def V (L : Site H) (h : H → MaterialSmallMatrix) :=
  actualMaterialLocalMetricTest L.p.κ L.F L.U L.I L.d L.N L.C h

def offset (L : Site H) (h : H → MaterialSmallMatrix) :=
  actualMovingRegisteredOffset L.p L.X L.d L.N h

def Valid (L : Site H) (O : Set H) :=
  IsOpen O ∧ ∀ q ∈ O, L.Domain q ∧ L.Regular q

variable {O : Set H} {h : H → MaterialSmallMatrix}
attribute [local irreducible] Matrix.det actualMaterialMissingArray actualMaterialLocalMetricTest
  actualMaterialRaisedSymbols actualMaterialScalarLift actualMaterialXiCovariant materialMetricVariation

theorem Valid.gram (a : L.Valid O) (hq : q ∈ O) :
    ∀ᶠ x in 𝓝 q, (L.gram x).det ≠ 0 :=
  (show ∀ᶠ x in 𝓝 q,x∈O from a.1.mem_nhds hq).mono fun x hx => (a.2 x hx).2.gram

theorem Valid.coeff (a : L.Valid O) (ell : Tangent →L[ℝ] ℝ) :
    ActualMetricExpressionCoefficientData L.p.κ L.F L.U L.I L.d L.N L.C ell O := by
  have N (x : H) (hx : x∈O) (i : Fin 9) :
      SmoothMaterialTangent (fun y=>L.N y i) x := by
    have t := (a.2 x hx).1.smN (a.2 x hx).2.gram i
    exact ⟨contDiffAt_pi.mp t.fst,t.snd⟩
  exact original_smooth_computed_metric_expression_coefficients L.p.κ L.F L.U L.I L.d
    L.N ell O (fun x hx => (a.2 x hx).1.fields) N
    (fun x hx => (a.2 x hx).2.gram) (fun x hx => (a.2 x hx).2.nine)
    (fun x hx => (a.2 x hx).2.cofactor) (fun x hx => (a.2 x hx).2.curl)

theorem Valid.read (a : L.Valid O) (h : H → MaterialSmallMatrix) (ell : Tangent →L[ℝ] ℝ) :
    EqOn (eval (actualMetricJetSlots h)
      (actualMetricScalarLiftExpression L.p.κ L.F L.U L.I L.d L.N L.C ell))
        (fun x => ell (L.V h x)) O :=
  fun x hx => original_actual_metric_lift_expression_exact L.p.κ L.F L.U L.I L.d L.N L.C h ell x
    (a.gram hx)

theorem Valid.smV (a : L.Valid O) (hh : ∀ x ∈ O, MaterialSmoothRows h x)
    (hq : q ∈ O) : ContDiffAt ℝ ∞ (L.V h) q := by
  have coord (ell : Tangent →L[ℝ] ℝ) : ContDiffAt ℝ ∞ (fun x => ell (L.V h x)) q := by
    have d := actualMetricExpression_coefficients_smooth L.p.κ L.F L.U L.I L.d L.N L.C ell O
      (a.coeff ell)
    have i : ∀ k,ContDiffOn ℝ ∞ (actualMetricJetSlots h k) O :=
      fun k x hx => (hh x hx k.1 k.2).contDiffWithinAt
    have ev := (actualMetricScalarLiftExpression L.p.κ L.F L.U L.I L.d L.N L.C ell).eval_smooth
      _ a.1 d i
    exact (ev.congr (a.read h ell).symm).contDiffAt (a.1.mem_nhds hq)
  let b := Module.finBasis ℝ Tangent
  have eq : L.V h = fun x => ∑ i,(b.coord i).toContinuousLinearMap (L.V h x) • b i := by
    funext x
    exact (b.sum_repr (L.V h x)).symm
  apply ContDiffAt.congr_of_eventuallyEq _ (Filter.EventuallyEq.of_eq eq)
  exact ContDiffAt.sum (s:=Finset.univ) fun i _ => (coord _).smul contDiffAt_const

theorem Valid.ten (a : L.Valid O) (hh : ∀ x ∈ O, MaterialSmoothRows h x)
    (hq : q∈O) (sym : ∀ i j,h q i j=h q j i) :
    ∀ i j, materialMetricVariation L.p.κ L.F L.U L.I (L.V h) (L.d i) (L.d j) q = h q i j := by
  obtain ⟨d,r⟩ := a.2 q hq
  have near : ∀ᶠ x in 𝓝 q, L.Domain x ∧ L.Regular x := by
    filter_upwards [a.1.mem_nhds hq] with x hx using a.2 x hx
  have nx := near.mono fun x hx => hx.1.normal hx.2.gram
  have rk := near.mono fun _ hx => hx.2.nine
  have cc := near.mono fun _ hx => hx.2.cofactor
  have c := d.smC r.gram r.nine
  have v : SmoothMaterialTangent (L.V h) q :=
    ⟨contDiffAt_pi.mp (a.smV hh hq).fst,(a.smV hh hq).snd⟩
  have hf : ContDiffAt ℝ ∞ (actualMaterialPrescribedHalfTrace L.C h) q :=
    (ContDiffAt.sum (s:=Finset.univ) (fun i _ => ContDiffAt.sum (s:=Finset.univ)
      (fun j _ => (c i j).mul (hh q hq i j)))).div_const 2
  have u := original_actual_smooth_material_density_Omega L.d L.C L.Γ q c r.cofactor (d.smΓ r.gram)
  have X := original_actual_smooth_material_scalar_lift L.d L.C L.Γ _ q c r.cofactor (d.smΓ r.gram) hf r.curl
  have B (i j : Fin 4) := original_actual_moving_correction_second_form_symmetric L.p L.X
      d.sx ⟨fun i => (d.chart.lab i).contDiffAt.of_le le_top,
        d.chart.compact.contDiffAt.of_le le_top,d.chart.inverse.contDiffAt.of_le le_top⟩
      (L.d i) (L.d j)
  exact original_smooth_computed_correction_metric_right_inverse L.p.κ (F:=L.F) (U:=L.U) (Ui:=L.I)
    (q:=q) L.d d.fields B L.N h (a.gram hq) nx rk sym
    (fun i j=>(c i j).differentiableAt (by simp)) cc u hf r.curl
    (fun i=>(X i).differentiableAt (by simp)) v.differentiableMaterialTest

#print axioms Valid.ten
#print axioms Valid.smV

end Site
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9
end
