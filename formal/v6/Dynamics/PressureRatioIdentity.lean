import Dynamics.PressureGapExpansion

/-! §25 literal bridge: the shifted closed expression is the ratio of
the integrated positive cuts of those exact two scalars and two Majoranas.
The finite-circle sign or a spectral proxy plays no role. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureGapExpansion
open PressureLineMoments

def quartetMoment (y a b t : ℝ) (j : ℕ) :=
  pressureMoment (scalarCut (y+t*a)) (y+t*a) j +
  pressureMoment (scalarCut (y+t*b)) (y+t*b) j +
  pressureMoment (majoranaCut y) y j +
  pressureMoment (majoranaCut (y+t*(a+b))) (y+t*(a+b)) j

theorem true_quartet_static_and_moment_ratio (y a b t : ℝ)
    (hy : 0<y) (ha : 0≤a) (hb : 0≤b) (ht : 0≤t) :
    quartetMoment y a b t 2=1/(4*Real.pi) ∧
    quartetMoment y a b t 3/quartetMoment y a b t 2=shiftedLineMomentRatio y a b t := by
  have hA : 0<y+t*a := by positivity
  have hB : 0<y+t*b := by positivity
  have hC : 0<y+t*(a+b) := by positivity
  have hW : quartetMoment y a b t 2=1/(4*Real.pi) :=
    quartet_mass_independent_pressure _ _ _ _ hA hB hy hC
  refine ⟨hW, ?_⟩
  rw [hW]
  unfold quartetMoment shiftedLineMomentRatio
  rw [(actual_scalar_pressure_moments _ hA).2,(actual_scalar_pressure_moments _ hB).2,
    (actual_majorana_pressure_moments _ hy).2,(actual_majorana_pressure_moments _ hC).2]
  field_simp [Real.pi_ne_zero,hA.ne',hB.ne',hy.ne',hC.ne']
  <;> ring

#print axioms true_quartet_static_and_moment_ratio
end SAQG.Full.Dynamics.PressureGapExpansion
