import Gravity.AreaCarrierDensityFlow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! C² regular label map, differential of Eulerian transport, and the
original density and line-endpoint laws (lines 7354–7368). The common
regular chart has `p=(t,ell,a1,a2)` and maps `q ↦ (q.1,X q)`.
The same proof applies to the timelike and material-line direction. -/
open Filter Topology
open scoped Matrix
noncomputable section
namespace SAQG.Gravity.AreaCarrier
set_option maxHeartbeats 1600000

abbrev LabelSpace := Fin 3→ℝ
abbrev MovingLabelChart := ℝ × LabelSpace

def carrierLabelAxis (i : Fin 3) : MovingLabelChart := (0,Pi.single i 1)

def carrierLabelTime : MovingLabelChart := (1,0)

def carrierLabelMatrix (X : MovingLabelChart→LabelSpace) (p : MovingLabelChart) : LabelJacobian :=
  fun i j => fderiv ℝ X p (carrierLabelAxis j) i

def carrierEulerMap (X : MovingLabelChart→LabelSpace) (p : MovingLabelChart) : MovingLabelChart :=
  (p.1,X p)

private theorem carrier_label_linear_expansion (L : MovingLabelChart→L[ℝ] LabelSpace)
    (x : LabelSpace) (i : Fin 3) :
    L (0,x) i=∑ j,L (carrierLabelAxis j) i*x j := by
  have he : (0,x) = (∑ j : Fin 3,x j • carrierLabelAxis j) := by
    apply Prod.ext
    · simp [carrierLabelAxis,Fin.sum_univ_three]
    · funext k
      fin_cases k <;> simp [carrierLabelAxis,Fin.sum_univ_three]
  nth_rw 1 [he]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Commuting genuine C² mixed derivatives and ordinary chain rule give
`∂_d A=(D_x U) A` from `∂_d X=U(t,X)`; no derivative-of-determinant or
expansion formula was assumed. -/
theorem actual_carrier_chart_gradient_transport (X U : MovingLabelChart→LabelSpace)
    (p d : MovingLabelChart) (hX : ContDiffAt ℝ 2 X p)
    (hU : ContDiffAt ℝ 1 U (carrierEulerMap X p))
    (registered : (fun q => fderiv ℝ X q d) =ᶠ[𝓝 p] (fun q => U (carrierEulerMap X q))) :
    let A := fun s : ℝ => carrierLabelMatrix X (p+s • d)
    let B := carrierLabelMatrix U (carrierEulerMap X p)
    ∀ i j, HasDerivAt (fun s => A s i j) ((B*A 0) i j) 0 := by
  intro A B i j
  let e := carrierLabelAxis j
  let D₁ := ContinuousLinearMap.apply ℝ LabelSpace e
  let D₂ := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) i
  have hh := (hX.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have hL := (D₂.hasFDerivAt.comp p (D₁.hasFDerivAt.comp p hh.hasFDerivAt))
  have hLine : HasDerivAt (fun s : ℝ => p+s • d) d 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const d).const_add p)
  have hDirect : HasDerivAt (fun s => A s i j)
      (fderiv ℝ (fderiv ℝ X) p d e i) 0 := by
    simpa [A,carrierLabelMatrix,D₁,D₂,e,Function.comp_def] using
      hL.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have commute := hX.isSymmSndFDerivAt (by simp) d e
  have hA : HasFDerivAt (fun q => fderiv ℝ X q d)
      ((ContinuousLinearMap.apply ℝ LabelSpace d).comp (fderiv ℝ (fderiv ℝ X) p)) p :=
    (ContinuousLinearMap.apply ℝ LabelSpace d).hasFDerivAt.comp p hh.hasFDerivAt
  have hXi := (hX.differentiableAt (by decide)).hasFDerivAt
  have hU' := (hU.differentiableAt (by decide)).hasFDerivAt
  have hB := hU'.comp p (hasFDerivAt_fst.prodMk hXi)
  have hMix : fderiv ℝ (fderiv ℝ X) p e d =
      fderiv ℝ U (carrierEulerMap X p) (0,fderiv ℝ X p e) := by
    have hv := congrArg (fun L : MovingLabelChart→L[ℝ] LabelSpace => L e)
      ((hA.fderiv.symm.trans (registered.fderiv_eq (𝕜:=ℝ))).trans hB.fderiv)
    exact hv
  have heq : (B*A 0) i j = fderiv ℝ (fderiv ℝ X) p d e i := by
    rw [commute,hMix,carrier_label_linear_expansion]
    simp [A,B,carrierLabelMatrix,e,Matrix.mul_apply,mul_comm]
  rw [heq]
  exact hDirect

/-- Actual determinant expansion and the original density source on a
regular material chart. `n` is the conserved transverse label weight,
constant on this time line. -/
theorem original_actual_regular_chart_density (X v : MovingLabelChart→LabelSpace)
    (p : MovingLabelChart) (hX : ContDiffAt ℝ 2 X p)
    (hv : ContDiffAt ℝ 1 v (carrierEulerMap X p))
    (registered : (fun q => fderiv ℝ X q carrierLabelTime) =ᶠ[𝓝 p] (fun q => v (carrierEulerMap X q)))
    (hJ : 0<(carrierLabelMatrix X p).det) (lam : ℝ→ℝ) (T n alpha : ℝ)
    (hl : HasDerivAt lam (-alpha*lam 0) 0) :
    let A := fun s : ℝ => carrierLabelMatrix X (p+s • carrierLabelTime)
    let B := carrierLabelMatrix v (carrierEulerMap X p)
    HasDerivAt (fun s => Real.log (A s).det) B.trace 0 ∧
    deriv (fun s => transportedRibbonDensity T n (lam s) (A s)) 0+
      transportedRibbonDensity T n (lam 0) (A 0)*B.trace=
        -alpha*transportedRibbonDensity T n (lam 0) (A 0) := by
  intro A B
  have hh := actual_carrier_chart_gradient_transport X v p carrierLabelTime hX hv registered
  have hD : 0<(A 0).det := by simpa [A] using hJ
  exact ⟨actual_label_expansion_log A 0 B hD hh,actual_ribbon_eulerian_density_at A lam T n 0 alpha B hD hh hl⟩

/-- Pointwise spatial divergence of `re = T n₀ (∂_ell X)/D` on the true
regular endpoint-free chart. Along the line the transverse label weight
is constant; its derivatives transverse to the line are irrelevant. -/
theorem original_actual_regular_chart_has_no_end_source (X e : MovingLabelChart→LabelSpace)
    (p : MovingLabelChart) (hX : ContDiffAt ℝ 2 X p)
    (he : ContDiffAt ℝ 1 e (carrierEulerMap X p))
    (registered : (fun q => fderiv ℝ X q (carrierLabelAxis 0)) =ᶠ[𝓝 p] (fun q => e (carrierEulerMap X q)))
    (hJ : 0<(carrierLabelMatrix X p).det) (T n : ℝ) :
    let A := fun s : ℝ => carrierLabelMatrix X (p+s • carrierLabelAxis 0)
    let B := carrierLabelMatrix e (carrierEulerMap X p)
    deriv (fun s => (T*n)/(A s).det) 0 + ((T*n)/(A 0).det)*B.trace=0 := by
  intro A B
  have hh := actual_carrier_chart_gradient_transport X e p (carrierLabelAxis 0) hX he registered
  have hD : 0<(A 0).det := by simpa [A] using hJ
  exact actual_ribbon_end_constraint_at A T n 0 B hD hh

#print axioms actual_carrier_chart_gradient_transport
#print axioms original_actual_regular_chart_density
#print axioms original_actual_regular_chart_has_no_end_source
end SAQG.Gravity.AreaCarrier
