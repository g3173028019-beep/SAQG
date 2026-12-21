import Dynamics.PressurePhaseRatio
import Dynamics.PressureRatioIdentity

/-! The §25 unfitted discrepancy as a theorem about the actual integrals
in both channels. Its left side is written directly in the four-cut
moments rather than the already simplified rational proxy. -/
noncomputable section
open Filter Set Topology
open SAQG.Full.Dynamics.PressureLineMoments
open SAQG.Full.Dynamics.PressureGapExpansion
namespace SAQG.Full.Dynamics

theorem actual_cut_integral_vs_loaded_phase_weak_shift (y a b : ℝ)
    (hy : 0<y) (ha : 0≤a) (hb : 0≤b) :
    Tendsto (fun t => ((quartetMoment y a b t 3/quartetMoment y a b t 2) -
      actualPhaseTwo y a b t/(6*actualPhaseOne y a b t))/t^2) (𝓝[>] 0)
      (𝓝 ((5*(a^2+b^2)-18*a*b)/(360*y^3))) := by
  apply (actual_line_phase_weak_shift_coefficient y a b hy ha hb).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  have hpos : 0<t := ht
  rw [(true_quartet_static_and_moment_ratio y a b t hy ha hb hpos.le).2]

#print axioms actual_cut_integral_vs_loaded_phase_weak_shift
end SAQG.Full.Dynamics
