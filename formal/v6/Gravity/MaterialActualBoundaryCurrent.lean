import Gravity.MaterialFullPullbackVariation

/-! Original §9 ll.2869–2887. The 2 E_g X Y term in the surface
potential is the actual integration-by-parts boundary density of the
literal induced Gram variation, not a new momentum or an axiom. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Set Filter
open scoped BigOperators Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def materialMetricBoundaryCurrent (κ : ℝ) (F : H→Laboratory) (U C : H→M3)
    (dir : Fin 4→H) (E : H→Fin 4→Fin 4→ℝ) (Y : H→Tangent)
    (i : Fin 4) (q : H) : ℝ :=
  2*∑ j,E q i j*targetPair κ (Y q) (targetVelocity F U C (dir j) q)

private theorem partial_finite_sum {N : Type} [Fintype N] {h : N→H→ℝ} {q : H}
    (hs : ∀ i,DifferentiableAt ℝ (h i) q) (e : H) :
    scalarPartial (fun x=>∑ i,h i x) e q=∑ i,scalarPartial (h i) e q := by
  simp only [scalarPartial]
  have hD := HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(hs i).hasFDerivAt)
  rw [hD.fderiv]
  exact map_sum (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) e) _ _

private theorem partial_prod {A B : H→ℝ} {q : H} (hA : DifferentiableAt ℝ A q)
    (hB : DifferentiableAt ℝ B q) (e : H) :
    scalarPartial (fun x=>A x*B x) e q=scalarPartial A e q*B q+A q*scalarPartial B e q := by
  simp only [scalarPartial]
  rw [(hA.hasFDerivAt.fun_mul hB.hasFDerivAt).fderiv]
  change A q*(fderiv ℝ B q) e+B q*(fderiv ℝ A q) e=
    (fderiv ℝ A q) e*B q+A q*(fderiv ℝ B q) e
  ring

/-- On the literal chart, the metric Euler work splits into the bulk
projection and a divergence with exactly the manuscript's factor of 2. -/
theorem original_actual_metric_work_boundary_product_rule
    (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {q : H}
    (h : AnalyticFieldAt F U C q) (dir : Fin 4→H) (E : H→Fin 4→Fin 4→ℝ)
    (he : ∀ i j,DifferentiableAt ℝ (fun x=>E x i j) q)
    (sym : ∀ i j,E q i j=E q j i) (Y : H→Tangent) (hY : AnalyticTangent Y q) :
    let Ylow := fun j x=>targetPair κ (Y x) (targetVelocity F U C (dir j) x)
    (∑ i,∑ j,E q i j*materialMetricVariation κ F U C Y (dir i) (dir j) q) =
      (∑ i,scalarPartial (materialMetricBoundaryCurrent κ F U C dir E Y i) (dir i) q)-
      2*(∑ i,∑ j,scalarPartial (fun x=>E x i j) (dir i) q*Ylow j q)-
      2*(∑ i,∑ j,E q i j*targetPair κ (Y q) (secondForm F U C (dir i) (dir j) q)) := by
  intro Ylow
  have Yd (j : Fin 4) : DifferentiableAt ℝ (Ylow j) q :=
    (targetPair_analytic κ hY (targetVelocity_analytic h.lab h.compact h.inverse (dir j))).differentiableAt
  have P (i j : Fin 4) :
      scalarPartial (fun x=>E x i j*Ylow j x) (dir i) q=
      scalarPartial (fun x=>E x i j) (dir i) q*Ylow j q+E q i j*scalarPartial (Ylow j) (dir i) q :=
    partial_prod (he i j) (Yd j) (dir i)
  have H (i : Fin 4) :
      scalarPartial (materialMetricBoundaryCurrent κ F U C dir E Y i) (dir i) q=
        2*(∑ j,(scalarPartial (fun x=>E x i j) (dir i) q*Ylow j q+
              E q i j*scalarPartial (Ylow j) (dir i) q)) := by
    let a := fun x=>∑ j,E x i j*Ylow j x
    have A : DifferentiableAt ℝ a q :=
      (HasFDerivAt.fun_sum (u:=Finset.univ)
        (fun j _=>((he i j).mul (Yd j)).hasFDerivAt)).differentiableAt
    change scalarPartial (fun x=>2*a x) (dir i) q=_
    have z : scalarPartial (fun _ : H=>(2:ℝ)) (dir i) q=0 := by simp [scalarPartial]
    rw [partial_prod (differentiableAt_const _) A (dir i),z,zero_mul,zero_add]
    rw [show scalarPartial a (dir i) q = ∑ j,scalarPartial (fun x=>E x i j*Ylow j x) (dir i) q from
      partial_finite_sum (h:=fun j x=>E x i j*Ylow j x) (fun j=>(he i j).mul (Yd j)) (dir i)]
    simp_rw [P]
  have replace (i j : Fin 4) :
      materialMetricVariation κ F U C Y (dir i) (dir j) q =
        scalarPartial (Ylow j) (dir i) q+scalarPartial (Ylow i) (dir j) q-
          2*targetPair κ (Y q) (secondForm F U C (dir i) (dir j) q) :=
    actual_material_metric_response_from_covariant_leibniz κ h hY (dir i) (dir j)
  have exchange :
      (∑ i,∑ j,E q i j*scalarPartial (Ylow i) (dir j) q)=
        ∑ i,∑ j,E q i j*scalarPartial (Ylow j) (dir i) q := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [sym j i]
  let A (i j : Fin 4) := E q i j*scalarPartial (Ylow j) (dir i) q
  let S (i j : Fin 4) := E q i j*scalarPartial (Ylow i) (dir j) q
  let B (i j : Fin 4) := scalarPartial (fun x=>E x i j) (dir i) q*Ylow j q
  let Cc (i j : Fin 4) := E q i j*targetPair κ (Y q) (secondForm F U C (dir i) (dir j) q)
  have R (i j : Fin 4) :
      E q i j*materialMetricVariation κ F U C Y (dir i) (dir j) q =
        A i j+S i j-2*Cc i j := by
    rw [replace]
    unfold A S Cc
    ring
  have D (i : Fin 4) :
      scalarPartial (materialMetricBoundaryCurrent κ F U C dir E Y i) (dir i) q =
        2*(∑ j,(B i j+A i j)) := H i
  simp_rw [R,D]
  change (∑ i,∑ j,(A i j+S i j-2*Cc i j)) =
    (∑ i,2*(∑ j,(B i j+A i j)))-2*(∑ i,∑ j,B i j)-2*(∑ i,∑ j,Cc i j)
  have Ex : (∑ i,∑ j,S i j)=∑ i,∑ j,A i j := exchange
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Ex]
  generalize (∑ i,∑ j,A i j)=a
  generalize (∑ i,∑ j,B i j)=b
  generalize (∑ i,∑ j,Cc i j)=c
  ring

def originalMaterialImprovement (metricCurrent markCurrent : ℝ) : ℝ := metricCurrent+markCurrent

/-- The other face term is exactly the mark current multiplying
j−ρM; product-rule linearization vanishes when the Euler density
and its first variation both vanish. -/
theorem original_material_improvement_on_shell_variation
    (E B L P : ℝ→ℝ) (e b l p : ℝ) (a : ℝ)
    (he : HasDerivAt E e a) (hb : HasDerivAt B b a)
    (hl : HasDerivAt L l a) (hp : HasDerivAt P p a)
    (e0 : E a=0) (e1 : e=0) (l0 : L a=0) (l1 : l=0) :
    originalMaterialImprovement (2*E a*B a) (L a*P a)=0 ∧
    HasDerivAt (fun t=>originalMaterialImprovement (2*E t*B t) (L t*P t)) 0 a := by
  refine ⟨by simp [originalMaterialImprovement,e0,l0],?_⟩
  have H := ((he.const_mul 2).fun_mul hb).fun_add (hl.fun_mul hp)
  simpa [originalMaterialImprovement,e0,e1,l0,l1] using H

#print axioms original_actual_metric_work_boundary_product_rule
#print axioms original_material_improvement_on_shell_variation
end SAQG.Sections.Gravity.MaterialGramConnection
