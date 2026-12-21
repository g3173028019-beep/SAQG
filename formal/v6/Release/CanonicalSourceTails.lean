import Release.CanonicalHalflineNorm

/-! Literal running q and actual outgoing overlap tail, rather than freely
supplied scalar functions. The input profile class is continuous and
square-integrable; the full closure to arbitrary L² data is separate. -/
namespace SAQG.Release.Canonical
open Filter MeasureTheory Set
open scoped Topology Interval InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def incidentQ (χ : ℝ) (v : ℝ→G) (s : ℝ) : ℝ :=
  1-χ*(∫ t in 0..s, ‖v t‖^2)

def incidentTail (v g : ℝ→G) (s : ℝ) : ℂ :=
  ∫ t in Ioi s, inner ℂ (v t) (g t)

omit [InnerProductSpace ℂ G] in theorem incidentQ_derivative (χ : ℝ) (v : ℝ→G) (hc : Continuous v)
    (hvi : Integrable (fun t => ‖v t‖^2)) (s : ℝ) :
    HasDerivAt (incidentQ χ v) (-χ*‖v s‖^2) s := by
  have hcont : Continuous (fun t => ‖v t‖^2) := hc.norm.pow 2
  have h := intervalIntegral.integral_hasDerivAt_right (hvi.intervalIntegrable (a:=0) (b:=s))
    (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
  convert (hasDerivAt_const s (1:ℝ)).sub (h.const_mul χ) using 1
  · rfl
  · ring

omit [InnerProductSpace ℂ G] in theorem incidentQ_bound (χ : ℝ) (v : ℝ→G)
    (hχ : 0≤χ) (hvi : IntegrableOn (fun t => ‖v t‖^2) (Ioi 0)) (s : ℝ) (hs : 0≤s) :
    1-χ*(∫ t in Ioi 0, ‖v t‖^2) ≤ incidentQ χ v s := by
  unfold incidentQ
  rw [intervalIntegral.integral_of_le hs]
  have he : (Ioc 0 s : Set ℝ) ≤ᵐ[volume] Ioi 0 :=
    .of_forall (fun _ h => h.1)
  have h := setIntegral_mono_set hvi
    (Filter.Eventually.of_forall fun t => sq_nonneg ‖v t‖) he
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h hχ) _

theorem incident_overlap_integrable (v g : ℝ→G) (hv : Continuous v) (hg : Continuous g)
    (hvi : Integrable (fun t => ‖v t‖^2))
    (hgi : Integrable (fun t => ‖g t‖^2)) :
    Integrable (fun t => inner ℂ (v t) (g t)) := by
  have hc : Continuous (fun t => inner ℂ (v t) (g t)) := hv.inner hg
  refine ((hvi.add hgi).const_mul (1/2:ℝ)).mono' hc.aestronglyMeasurable ?_
  refine .of_forall fun t => (norm_inner_le_norm _ _).trans ?_
  change ‖v t‖*‖g t‖ ≤ (1/2:ℝ)*(‖v t‖^2+‖g t‖^2)
  nlinarith [sq_nonneg (‖v t‖-‖g t‖)]

theorem incidentTail_derivative (v g : ℝ→G) (hv : Continuous v) (hg : Continuous g)
    (hf : Integrable (fun t => inner ℂ (v t) (g t))) (s : ℝ) :
    HasDerivAt (incidentTail v g) (-(inner ℂ (v s) (g s))) s := by
  let f : ℝ → ℂ := fun t => inner ℂ (v t) (g t)
  have hc : Continuous f := hv.inner hg
  have h := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (a:=0) (b:=s))
    (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt
  have e : incidentTail v g = fun u => (∫ t in Ioi (0:ℝ), f t) - ∫ t in 0..u, f t := by
    funext u
    have eq := intervalIntegral.integral_interval_add_Ioi
      (hf.integrableOn (s:=Ioi (0:ℝ))) (hf.integrableOn (s:=Ioi u))
    change (∫ t in Ioi u, f t)=_
    rw [←eq,add_sub_cancel_left]
  rw [e]
  convert (hasDerivAt_const s (∫ t in Ioi (0:ℝ), f t)).sub h using 1; simp

#print axioms incidentQ_derivative
#print axioms incidentQ_bound
#print axioms incident_overlap_integrable
#print axioms incidentTail_derivative
end
end SAQG.Release.Canonical
