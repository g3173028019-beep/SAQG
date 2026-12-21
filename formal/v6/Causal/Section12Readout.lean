import Causal.Section12Robertson
import Causal.Section12FourierPulse
import Causal.ActualAllHeightRefinement
/-! Measured one-pulse expectation, not merely a classical affine readout.
All normalized Schwartz packets of any shape, at the actual refined interval. -/
namespace SAQG.Causal.Section12
open MeasureTheory Complex Filter SchwartzMap SAQG.Causal.FacetTransport
open scoped Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 420000
def kicked (h r : ℝ) (f : Test) : Test:=f.compSubConstCLM ℂ (kickDelta h r)
private theorem kicked_incl (h r : ℝ) (f : Test) :
    incl (kicked h r f)=kickSpectrum h r (incl f) := by
  let m:=measurePreserving_add_right (volume:Measure ℝ) (-(kickDelta h r))
  apply Lp.ext
  filter_upwards [(kicked h r f).coeFn_toLp two_ne_zero volume,Lp.coeFn_compMeasurePreserving (incl f) m,
    m.quasiMeasurePreserving.ae (f.coeFn_toLp two_ne_zero volume)] with x a b e
  change incl (kicked h r f) x=_ at a;change kickSpectrum h r (incl f) x=_ at b
  rw [a,b];exact e.symm

theorem kick_propagated_coordinate (h r t : ℝ) (H : h≠0) (f : Test) :
    SY h t (kicked h r f)=kicked h r (SY h t f)+((t*r:ℝ):ℂ)•kicked h r f := by
  ext k
  let d:=kickDelta h r
  have F : deriv (kicked h r f) k=deriv f (k-d) := by
    change deriv (fun x=>f (x-d)) k=_
    exact deriv_comp_sub_const f d k
  change xOp (kicked h r f) k+(t:ℂ)*SP h (kicked h r f) k=(SX f (k-d)+(t:ℂ)*SP h f (k-d))+((t*r:ℝ):ℂ)*f (k-d)
  simp only [SP_eval,SX_eval,xOp,pOp,F]
  change _+_*(↑(2*Real.pi*h*k:ℝ)*f (k-d))=_
  push_cast;unfold d kickDelta;push_cast
  field_simp [Complex.ofReal_ne_zero.mpr H,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring

theorem pulse_expectation_shift (h r t : ℝ) (H : h≠0) (f : Test) (F : ‖incl f‖=1) :
    inner ℂ (incl (kicked h r f)) (incl (SY h t (kicked h r f)))-inner ℂ (incl f) (incl (SY h t f))=(r*t:ℝ) := by
  let A:Wave→ₗᵢ[ℂ]Wave:=Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume (-(kickDelta h r)))
  have M (w : Test) : incl (kicked h r w)=A (incl w) := kicked_incl h r w
  rw [kick_propagated_coordinate _ _ _ H,map_add,map_smul,inner_add_right,inner_smul_right,M,M,A.inner_map_map,A.inner_map_map,inner_self_eq_norm_sq_to_K,F]
  push_cast;ring

theorem charge_normalized_measured_shift (h r c x y : ℝ) (H : h≠0) (R : r≠0) (hc : 0<c) (f : Test) (F : ‖incl f‖=1) :
    let a:=heightMetricA;let E:ℝ:=sourceReferenceEquatorRat;let Z:ℝ:=sourceReferencePolesRat
    let T:=refinedInterval (actualRefinementClockCoeff c hc) a E Z x y
    c*((inner ℂ (incl (kicked h r f)) (incl (SY h T (kicked h r f)))-inner ℂ (incl f) (incl (SY h T f))).re/r)=
     (16*(sourceReferenceStep c hc).volume*(sourceReferenceStep c hc).sqrtA/9)*refinedInterval 1 a E Z x y := by
  dsimp only;rw [pulse_expectation_shift _ _ _ H f F,Complex.ofReal_re]
  have I (co a E Z x y : ℝ) : refinedInterval co a E Z x y=co*refinedInterval 1 a E Z x y := by
    unfold refinedInterval;rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro t _
    unfold heightRate;ring
  rw [I (actualRefinementClockCoeff c hc)];unfold actualRefinementClockCoeff
  field_simp [R,hc.ne'] <;> ring
#print axioms kick_propagated_coordinate
#print axioms pulse_expectation_shift
#print axioms charge_normalized_measured_shift
end
end SAQG.Causal.Section12
