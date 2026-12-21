import Release.AllBandExposure
import Release.MeasuredPairThresholds
import Release.AbelTransport

/-! Actual load and Källén threshold coordinates for each physical ordered pair. -/
namespace SAQG.Release.AllBandKallenAbel
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LoadedBranches SAQG.Full.Dynamics.LoadedBranchChart
open SAQG.Release.AllBandExposure
open SAQG.Release.MeasuredPairThresholds
open SAQG.Release.AbelTransport MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (S : SpectralPort ι) (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))

def loadThreshold (ij : ι×ι) (x t : ℝ) : ℝ := plusEdge S hv hd ij (x+t)

def loadSlope (ij : ι×ι) (x t : ℝ) : ℝ := plusSlope S hv hd ij (x+t)

def loadNumerator (ij : ι×ι) (x a b t : ℝ) : ℝ :=
  2*exposureProfile a b t*(projector S hv hd ij.1 (x+t)*projector S hv hd ij.2 (x+t))

def pairOpening (ij : ι×ι) (x a b y : ℝ) : ℝ :=
  openingDensity (loadThreshold S hv hd ij x) (loadSlope S hv hd ij x)
    (loadNumerator S hv hd ij x a b) (a+b) y

def transversalKernel (ij : ι×ι) (x a b s y : ℝ) : ℝ≥0∞ :=
  let t := Function.invFunOn (loadThreshold S hv hd ij x) (Icc 0 (a+b)) y
  if y < s then ENNReal.ofReal
    ((Real.sqrt (s-y))⁻¹*(Real.sqrt (s-minusEdge S hv hd ij (x+t)))⁻¹)
  else 0

theorem loadThreshold_cont (ij : ι×ι) (x T : ℝ) (hx : 0 ≤ x) :
    ContinuousOn (loadThreshold S hv hd ij x) (Icc 0 T) :=
  (pair_edge_contDiffOn S hv hd ij).continuousOn.comp (by fun_prop)
    (fun _ ht => add_nonneg hx ht.1)

theorem loadThreshold_strict (ij : ι×ι) (x T : ℝ) (hx : 0 ≤ x) :
    StrictMonoOn (loadThreshold S hv hd ij x) (Icc 0 T) := by
  intro t ht t' ht' hh
  exact pair_edge_strictMono S hv hd ij (add_nonneg hx ht.1) (add_nonneg hx ht'.1)
    (by linarith)

#print axioms loadThreshold_cont
#print axioms loadThreshold_strict

end
end SAQG.Release.AllBandKallenAbel
