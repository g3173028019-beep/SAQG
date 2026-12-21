import Gravity.MaterialActualTameMetricEstimate

/-! Open physical regularity domain for the exact computed inverse.
The determinant and curl conditions occur in the proper dependency
order, hence each later expression is continuous where needed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def actualComputedMetricRegularTube
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) (O : Set H) : Set H :=
  let g := actualMaterialGramArray κ F U Ui d
  let M := fun x=>actualMaterialNineNormalMatrix κ F U Ui x d (N x)
  let C := fun x=>actualMaterialMissingArray κ F U Ui x d (N x)
  let Γ := actualMaterialRaisedSymbols κ F U Ui d
  {q | q∈O ∧ (g q).det≠0 ∧ (M q).det≠0 ∧ (C q).det≠0 ∧
     actualMetricCurlDenominator d C Γ q≠0}

theorem original_actual_computed_metric_regular_tube_open
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H)
    (N : H→Fin 9→Tangent) {O : Set H} (hO : IsOpen O)
    (aF : ∀ q∈O,AnalyticFieldAt F U Ui q)
    (aN : ∀ q∈O,∀ i,AnalyticTangent (fun x=>N x i) q) :
    IsOpen (actualComputedMetricRegularTube κ F U Ui d N O) := by
  let g := actualMaterialGramArray κ F U Ui d
  let M := fun x=>actualMaterialNineNormalMatrix κ F U Ui x d (N x)
  let C := fun x=>actualMaterialMissingArray κ F U Ui x d (N x)
  let Γ := actualMaterialRaisedSymbols κ F U Ui d
  let Ω := actualMaterialDensityOmega d C Γ
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨ho,hg,hM,hC,hS⟩ := hq
  let af := aF q ho
  let an := aN q ho
  have gS : MaterialSmoothRows g q := fun i j=>
    ((targetPair_analytic κ (targetVelocity_analytic af.lab af.compact af.inverse (d i))
      (targetVelocity_analytic af.lab af.compact af.inverse (d j))).contDiffAt.of_le le_top)
  have mS : MaterialSmoothRows M q := by
    intro i j
    have S := secondForm_analytic af.lab af.compact af.inverse
      (d (materialNineMetricPair i).1) (d (materialNineMetricPair i).2)
    change ContDiffAt ℝ ∞ (fun x=>-2*targetPair κ (N x j) (secondForm F U Ui
      (d (materialNineMetricPair i).1) (d (materialNineMetricPair i).2) x)) q
    exact contDiffAt_const.mul ((targetPair_analytic κ (an j) S).contDiffAt.of_le le_top)
  have cs : MaterialSmoothRows C q := original_actual_computed_C_is_smooth κ af d N an hM
  have Γs := original_actual_raised_symbols_smooth κ af d hg
  have Ωs := original_actual_smooth_material_density_Omega d C Γ q cs hC Γs
  have A (j : Fin 3) : ContDiffAt ℝ ∞
      (materialActualCurl (d 0) (d j.succ) (fun x=>Ω x 0) (fun x=>Ω x j.succ)) q :=
    (original_material_smooth_scalar_partial (Ωs j.succ) (d 0)).sub
    (original_material_smooth_scalar_partial (Ωs 0) (d j.succ))
  have den : ContDiffAt ℝ ∞ (actualMetricCurlDenominator d C Γ) q :=
    ContDiffAt.sum (s:=Finset.univ) (fun j _=>(A j).pow 2)
  have H : ∀ᶠ y in 𝓝 q,y∈O := hO.mem_nhds ho
  filter_upwards [H,gS.det.continuousAt.eventually_ne hg,mS.det.continuousAt.eventually_ne hM,
    cs.det.continuousAt.eventually_ne hC,den.continuousAt.eventually_ne hS] with y a b c e f
  exact ⟨a,b,c,e,f⟩

#print axioms original_actual_computed_metric_regular_tube_open
end SAQG.Sections.Gravity.MaterialGramConnection
