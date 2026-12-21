import Dynamics.PressureEdge
import Release.MeasuredFirstOpening

/-! Compare the actual finite loaded orientation absorber with the
specified held line-pressure comparator positioned at the same threshold.
No equality of the higher thresholds or of the two spectra is assumed.
The 3/2 coefficient concerns the clamped absorber, not a pole of N. -/
noncomputable section
open Filter Set Topology MeasureTheory
open SAQG.Quantum
open SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Release.MeasuredFirstBranch SAQG.Release.MeasuredFirstOpening
namespace SAQG.Full.Dynamics.PressureLineMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_finite_port_vs_held_pressure_at_same_edge (S : SpectralPort ι)
    (B : BaseFirstTwo S) (M x a b δ u v : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i)
    (hDist : Function.Injective (baseGap S)) (hu : 0<u) (hw : 0<v) :
    let y := lowest S x
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let lo := 4*y
    let hi := min (4*lowest S (x+min a b))
      ((Real.sqrt y+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2)
    let R := fun h => regularRatio S B.first (y+h) y
    let p := (Ioo lo hi).piecewise (SAQG.Release.FirstBandProfile.density R lo) (spectralDensity P)
    Tendsto (fun h => clampedPairAbsorption p M (lo+h)/
      (h*shiftedPressureCut y u v (lo+h))) (𝓝[>] 0) (𝓝 (M/(12*Real.pi))) := by
  intro y P lo hi R p
  have hy : 0<y := by
    unfold y
    rw [lowest_eq S x hx]
    exact (loadedPort S x hx).positive _
  have hc : Tendsto (fun h : ℝ => clampedPairAbsorption p M (lo+h)/(h*Real.sqrt h))
      (𝓝[>] 0) (𝓝 (M*Real.sqrt lo/(96*Real.pi))) :=
    (actual_first_edge_observables S B M x a b δ hM hx ha hb hd hg hv hDist).2.2.1
  have hp : Tendsto (fun h => shiftedPressureCut y u v (lo+h)/Real.sqrt h)
      (𝓝[>] 0) (𝓝 (y/(2*Real.sqrt lo))) :=
    shifted_pressure_actual_root_opening y u v hy hu hw
  have hLo : 0<lo := by unfold lo; positivity
  have H := hc.div hp (by positivity : y/(2*Real.sqrt lo)≠0)
  have hQ : (M*Real.sqrt lo/(96*Real.pi))/(y/(2*Real.sqrt lo))=M/(12*Real.pi) := by
    have hs : 0<Real.sqrt lo := Real.sqrt_pos.2 hLo
    field_simp [hy.ne',Real.pi_ne_zero,hs.ne']
    have hsq : Real.sqrt lo ^ 2 = 4*y := Real.sq_sqrt hLo.le
    nlinarith [congrArg (fun t : ℝ => M*t) hsq]
  rw [hQ] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with h hh
  have hpos : 0<h := hh
  have hs : 0<Real.sqrt h := Real.sqrt_pos.2 hpos
  let Q := shiftedPressureCut y u v (lo+h)
  let C := clampedPairAbsorption p M (lo+h)
  change C/(h*Real.sqrt h)/(Q/Real.sqrt h)=C/(h*Q)
  by_cases hQ₀ : Q=0
  · simp [hQ₀]
  field_simp [hQ₀,hs.ne',hpos.ne']

#print axioms actual_finite_port_vs_held_pressure_at_same_edge
end SAQG.Full.Dynamics.PressureLineMoments
