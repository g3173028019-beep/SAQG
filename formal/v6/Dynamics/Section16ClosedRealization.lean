import Dynamics.Section16PoleMeasure
import Dynamics.ShearClosedForm

/-! The continuum graph of the exact §16 collective law. In particular
its literal infinite first moment rules out a second constant mode
in the same weighted form domain. No independent response mass is
introduced to make the graph closed. -/
namespace SAQG.Full.Dynamics.Section16ClosedRealization
open MeasureTheory Set Filter SAQG.Quantum
open Section16PoleMeasure
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1100000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_collective_first_moment_not_integrable (S : SpectralPort ι)
    (x a b δ : ℝ) (ha : 0<a) (hb : 0<b) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    ¬Integrable (fun s : ℝ=>s) (actualPoleMeasure S x a b δ hd hg).mu := by
  intro h
  have H := h.lintegral_lt_top
  rw [actual_pole_first_moment_top S x a b δ ha hb hd hg] at H
  exact (lt_irrefl ∞) H

theorem actual_collective_form_closed_unique (S : SpectralPort ι) (x a b δ : ℝ)
    (ha : 0<a) (hb : 0<b) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    let P := actualPoleMeasure S x a b δ hd hg
    IsClosed (range (shearEnergyGraph P)) ∧ Function.Injective (shearDisplacementL P) := by
  intro P
  let _ : IsFiniteMeasure P.mu := P.finite
  have hμ : P.mu≠0 := by
    intro h
    have H := actual_pole_first_moment_top S x a b δ ha hb hd hg
    change (∫⁻ s, ENNReal.ofReal s ∂P.mu)=∞ at H
    rw [h,lintegral_zero_measure] at H
    exact ENNReal.zero_ne_top H
  have hFin : P.mu univ≠∞ := (measure_lt_top _ _).ne
  have hPos : 0<P.mu univ := Measure.measure_univ_pos.2 hμ
  have hMass : 0<P.mass := ENNReal.toReal_pos hPos.ne' hFin
  exact ⟨shear_common_energy_form_closed P hMass,
    shear_unique_decomposition_if_first_moment_infinite P
      (actual_collective_first_moment_not_integrable S x a b δ ha hb hd hg)⟩

#print axioms actual_collective_first_moment_not_integrable
#print axioms actual_collective_form_closed_unique
end
end SAQG.Full.Dynamics.Section16ClosedRealization
