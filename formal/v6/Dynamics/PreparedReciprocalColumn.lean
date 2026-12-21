import Dynamics.DressedFluxGram
import Dynamics.PairExposure
import Dynamics.OrderFullPhysicalComparison

/-! §13 exact bridge from the measured reciprocal incidence to the same
loaded column and static determinant work, not a separate fitted guide. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Set SAQG.Quantum
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem reciprocal_incident_work_is_loaded_weight (S : SpectralPort ι) (j : ι) :
    reciprocalFluxWeight S j=S.w j := by
  rw [reciprocalFluxWeight_exact]
  unfold SpectralPort.w
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm (S.mass i) (S.mass j), mul_div_assoc]

theorem reciprocal_incidence_really_is_loaded_column (S : SpectralPort ι) (c : ℝ) :
    loadedSquaredMass S c =
      Matrix.diagonal (fun i => S.mass i^2)+c •
        Matrix.vecMulVec
          (fun j => Real.sqrt (reciprocalFluxWeight S j))
          (fun j => Real.sqrt (reciprocalFluxWeight S j)) := by
  unfold loadedSquaredMass spectralColumn
  simp_rw [reciprocal_incident_work_is_loaded_weight]

theorem actual_preparation_reciprocal_static_calibration (S : SpectralPort ι)
    (M x a b d : ℝ) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0<d)
    (hg : ∀ i, d≤S.mass i^2) :
    HasDerivWithinAt (pairKernelZ S.dynamics M x a b)
      (M*guideWorkJ S.dynamics x a b/(4*Real.pi)) (Ioi 0) 0 :=
  pair_calibration S.dynamics M x a b d hx ha hb hd (S.dynamics_gap d hg)

#print axioms reciprocal_incident_work_is_loaded_weight
#print axioms reciprocal_incidence_really_is_loaded_column
#print axioms actual_preparation_reciprocal_static_calibration
end SAQG.Full.Dynamics
