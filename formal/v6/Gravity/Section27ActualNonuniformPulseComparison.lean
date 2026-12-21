import Gravity.Section27PulseConsequencesAnalytic
import Gravity.Section27PulseLink

/-! Conditional original §27 comparison on the actual product metric at
one time. This file uses the same closed, finitely sewn quiet screen and
measured readout as the original tensor law. No prescribed one-core
height solution, map of its profile, or global existence is asserted. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
namespace SAQG.Full.Gravity.ProductScreen

theorem original_actual_closed_screen_dark_light_comparison {X I : Type}
    [TopologicalSpace X] [MeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (hμ : 0<quietArea μ)
    (D : X→Fields) (p : X→Point) (A : ℝ→ℝ) (u F : ℝ) (hF : 0<F)
    (ρ P : X→Point→ℝ)
    (commonA : ∀ x, (D x).A=A) (commonU : ∀ x, (p x).u=u)
    (quiet : ∀ x, ρ x (p x)=2*F*quietGaussian (D x) (p x))
    (law : ∀ x, fieldEquation (D x) F (ρ x) (P x) (p x) 0 0)
    (hpC : Continuous (fun x=>P x (p x)))
    (hpI : Integrable (fun x=>P x (p x)) μ)
    (hp : ∀ x,0≤P x (p x)) (dark light : X)
    (hDark : P dark (p dark)=0) (hLight : 0<P light (p light))
    (hLap : Integrable (fun x=>screenLaplacian (D x) (p x)) μ)
    (tiles : I→FluxBox)
    (atlas : (∫ x,screenLaplacian (D x) (p x) ∂μ)=∑ i,(tiles i).integralDiv)
    (seam : (I×Fin 4) ≃ (I×Fin 4))
    (cancel : ∀ e : I×Fin 4,(tiles (seam e).1).face (seam e).2=-(tiles e.1).face e.2) :
    let mean := quietMean μ (fun x=>P x (p x))
    deriv (deriv A) u<0 ∧ 0<screenLaplacian (D dark) (p dark) ∧
    -2*deriv (deriv A) u/A u=mean/(2*F*(A u)^2) ∧
    0<(-2*deriv (deriv A) u/A u) ∧
    -(screenLaplacian (D dark) (p dark))/(2*(A u)^2)= -(mean/(2*F*(A u)^2)) ∧
    -(screenLaplacian (D dark) (p dark))/(2*(A u)^2)<0 ∧
    screenTidalTrace (D dark) (p dark)=0 ∧
    screenTidalTrace (D light) (p light)=P light (p light)/(2*F*(A u)^2) ∧
    0<screenTidalTrace (D light) (p light) := by
  have closed := original_actual_finitely_sewn_closed_pulse μ hμ D p A u F ρ P commonA commonU
    quiet law hLap tiles atlas seam cancel
  have hA : 0<A u := by
    simpa only [commonA dark] using (D dark).A_pos u
  have hpArea : 0<μ.real univ := by
    simpa only [quietArea,Measure.real] using hμ
  have hMean : quietMean μ (fun x=>P x (p x))=(∫ x,P x (p x) ∂μ)/(μ.real univ) := by
    simp [quietMean,quietArea,Measure.real,div_eq_mul_inv]
  obtain ⟨hAcc,hL,hAterm,hAtermPos,hHterm,hHtermNeg,_,_,_⟩ :=
    original_nonuniform_one_core_pulse_contrast μ (fun x=>P x (p x))
      (fun x=>screenLaplacian (D x) (p x)) hpArea hpC hpI hp dark light hDark hLight
      F (A u) (deriv (deriv A) u) hF hA (closed.1.trans hMean)
      (fun x=> (closed.2 x).trans (by rw [hMean]))
  have zero := original_dark_patch_zero_tidal_trace (D dark) F (ρ dark) (P dark) (p dark)
    hF.ne' (quiet dark) (law dark) hDark
  have lit : screenTidalTrace (D light) (p light)=P light (p light)/(2*F*(A u)^2) := by
    rw [actual_dark_screen_tidal_trace,
      actual_original_focusing (D light) F (ρ light) (P light) (p light)
        hF.ne' (quiet light) (law light),commonA light,commonU light]
  dsimp only
  rw [hMean]
  exact ⟨hAcc,hL,hAterm,hAtermPos,hHterm,hHtermNeg,zero,lit,
    lit.symm ▸ div_pos hLight (by positivity)⟩

#print axioms original_actual_closed_screen_dark_light_comparison
end SAQG.Full.Gravity.ProductScreen
