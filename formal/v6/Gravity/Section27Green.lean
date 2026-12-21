import Gravity.Section27GaugeUniqueness
import Gravity.Section27SmoothGeometry
import Gravity.Section27Flux

/-! The original source's shift uniqueness on an oriented finite
coordinate screen. The Green identity is derived from the actual
Laplace--Beltrami flux with the actual height multiplier. Global
finite-atlas integral representations and matching oriented conormal
traces are explicit geometric hypotheses. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology Filter
namespace SAQG.Full.Gravity.ProductScreen

def screenEnergy (D : Fields) (p : Point) : ℝ :=
  s2 (fun i=>dH D p (liftIndex i)*gradH D p i)

def heightGradFlux (D : Fields) (p : Point) (i : SIndices) : ℝ :=
  height D p*areaGradFlux D p i

theorem actual_screen_energy_is_inverse_metric_quad (D : Fields) (p : Point) :
    screenEnergy D p =
    dirichletQuad (D.hi p.xy 0 0) (D.hi p.xy 0 1) (D.hi p.xy 1 1)
      (dH D p (liftIndex 0)) (dH D p (liftIndex 1)) := by
  simp only [screenEnergy,dirichletQuad,gradH,s2,D.hi_sym p.xy 1 0]
  ring

theorem actual_height_multiplier_divergence
    (D : Fields) (p : Point)
    (hdet : 0<detScreen D p)
    (HSmooth : ContDiff ℝ 2 (D.H p.u))
    (hiJoint : ∀ i j, ContDiff ℝ 1 (fun x=>D.hi x i j))
    (hFlux : ∀ i : SIndices, DifferentiableAt ℝ
      (fun t=>areaGradFlux D (shift p (liftIndex i) t) i) 0) :
    s2 (fun i=>coordDeriv (fun q=>heightGradFlux D q i) p (liftIndex i))=
      areaDensity D p*(height D p*screenLaplacian D p+screenEnergy D p) := by
  have prodD (i : SIndices) :
      coordDeriv (fun q=>heightGradFlux D q i) p (liftIndex i)=
        dH D p (liftIndex i)*areaGradFlux D p i +
        height D p*coordDeriv (fun q=>areaGradFlux D q i) p (liftIndex i) := by
    have hH := ((D.H_smooth p (liftIndex i)).differentiable
      (by norm_num : (2:WithTop ℕ∞)≠0) 0).hasDerivAt
    have hh := HasDerivAt.fun_mul hH (hFlux i).hasDerivAt
    simpa only [heightGradFlux,coordDeriv,dH,height,shift_zero] using hh.deriv
  have hL := actual_weighted_pulse_flux_from_genuine_smooth_chart D p hdet HSmooth hiJoint
  simp only [s2,prodD,screenEnergy,areaGradFlux] at hL ⊢
  linear_combination -(height D p)*hL

theorem actual_finitely_sewn_screen_green {X I : Type} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (D : X→Fields) (p : X→Point)
    (hH : Integrable (fun x=>height (D x) (p x)*screenLaplacian (D x) (p x)) μ)
    (hE : Integrable (fun x=>screenEnergy (D x) (p x)) μ)
    (B : I→FluxBox) (C : I→Fields) (pts : I→ℝ→ℝ→Point)
    (hdet : ∀ i x y, 0<detScreen (C i) (pts i x y))
    (hHsmooth : ∀ i x y, ContDiff ℝ 2 ((C i).H (pts i x y).u))
    (hiJoint : ∀ i j k, ContDiff ℝ 1 (fun z=>(C i).hi z j k))
    (hFlux : ∀ i x y j, DifferentiableAt ℝ
      (fun t=>areaGradFlux (C i) (shift (pts i x y) (liftIndex j) t) j) 0)
    (literal : ∀ i x y, (B i).Dx x y+(B i).Dy x y=
      s2 (fun j=>coordDeriv (fun q=>heightGradFlux (C i) q j) (pts i x y) (liftIndex j)))
    (representation : (∫ x, height (D x) (p x)*screenLaplacian (D x) (p x)+
        screenEnergy (D x) (p x) ∂μ)=
      ∑ i, ∫ x in (B i).a..(B i).b, ∫ y in (B i).c..(B i).d,
        areaDensity (C i) (pts i x y)*
          (height (C i) (pts i x y)*screenLaplacian (C i) (pts i x y)+
            screenEnergy (C i) (pts i x y)))
    (seam : (I×Fin 4) ≃ (I×Fin 4))
    (cancel : ∀ e : I×Fin 4,(B (seam e).1).face (seam e).2=-(B e.1).face e.2) :
    (∫ x,height (D x) (p x)*screenLaplacian (D x) (p x) ∂μ)=
      -(∫ x,screenEnergy (D x) (p x) ∂μ) := by
  have hR (i : I) (x y : ℝ) := actual_height_multiplier_divergence (C i) (pts i x y)
    (hdet i x y) (hHsmooth i x y) (hiJoint i) (hFlux i x y)
  have hlocal (i : I) (x y : ℝ) :
      areaDensity (C i) (pts i x y)*
          (height (C i) (pts i x y)*screenLaplacian (C i) (pts i x y)+
            screenEnergy (C i) (pts i x y))=(B i).Dx x y+(B i).Dy x y :=
    (hR i x y).symm.trans (literal i x y).symm
  simp_rw [hlocal] at representation
  have hz := actual_sewn_closed_flux B seam cancel
  unfold FluxBox.integralDiv at hz
  rw [integral_add hH hE,hz] at representation
  linarith

#print axioms actual_screen_energy_is_inverse_metric_quad
#print axioms actual_height_multiplier_divergence
#print axioms actual_finitely_sewn_screen_green
end SAQG.Full.Gravity.ProductScreen
