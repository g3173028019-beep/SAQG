import Release.HilbertRelease
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-! The actual continuum diagonal energy is an a.e. unbounded
multiplication graph on L², not an assumed closed graph. Pull it back
by the bounded triangular shift of the manuscript. -/
namespace SAQG.Release.RecordMassGraph
open Filter MeasureTheory Set
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 700000
variable {α : Type*} [MeasurableSpace α]

abbrev H (μ : Measure α) := Lp ℂ 2 μ

/-- The maximal graph: the product is required to be an actual L² vector.
No global boundedness of the multiplier is assumed. -/
def multiplicationGraph (μ : Measure α) (c : α → ℂ) : Set (H μ × H μ) :=
  {x | ∀ᵐ t ∂μ, x.2 t=c t*x.1 t}

theorem multiplicationGraph_closed (μ : Measure α) (c : α → ℂ) :
    IsClosed (multiplicationGraph μ c) := by
  refine IsSeqClosed.isClosed ?_
  intro u x hu hx
  have hx₁ : Tendsto (fun n => (u n).1) atTop (𝓝 x.1) :=
    continuous_fst.continuousAt.tendsto.comp hx
  have hx₂ : Tendsto (fun n => (u n).2) atTop (𝓝 x.2) :=
    continuous_snd.continuousAt.tendsto.comp hx
  obtain ⟨n,hn,hx₁ae⟩ := (tendstoInMeasure_of_tendsto_Lp hx₁).exists_seq_tendsto_ae
  have hx₂' : Tendsto (fun k => (u (n k)).2) atTop (𝓝 x.2) :=
    hx₂.comp hn.tendsto_atTop
  obtain ⟨m,hm,hx₂ae⟩ := (tendstoInMeasure_of_tendsto_Lp hx₂').exists_seq_tendsto_ae
  have he : ∀ᵐ t ∂μ, ∀ k, (u k).2 t=c t*(u k).1 t :=
    eventually_countable_forall.mpr hu
  filter_upwards [he,hx₁ae,hx₂ae] with t he h₁ h₂
  have hc : Tendsto (fun k => c t*(u (n (m k))).1 t) atTop (𝓝 (c t*x.1 t)) :=
    tendsto_const_nhds.mul (h₁.comp hm.tendsto_atTop)
  have hEq : (fun k => (u (n (m k))).2 t) = (fun k => c t*(u (n (m k))).1 t) :=
    funext fun k => he (n (m k))
  rw [hEq] at h₂
  exact tendsto_nhds_unique h₂ hc

/-- The specified diagonal graphs of the record and two incoming channels,
all now constructed on their literal mass-label L² spaces. -/
def diagonalEnergyGraph (ν : Measure ℝ) (σ : Measure ℝ) :
    Set ((H ν × (H σ × H σ)) × (H ν × (H σ × H σ))) :=
  let w : ℝ → ℂ := fun t => (Real.sqrt t : ℂ)
  {x | (x.1.1,x.2.1) ∈ multiplicationGraph ν w ∧
       (x.1.2.1,x.2.2.1) ∈ multiplicationGraph σ w ∧
       (x.1.2.2,x.2.2.2) ∈ multiplicationGraph σ w}

theorem diagonalEnergyGraph_closed (ν σ : Measure ℝ) :
    IsClosed (diagonalEnergyGraph ν σ) := by
  exact ((multiplicationGraph_closed ν _).preimage (by fun_prop)).inter
    (((multiplicationGraph_closed σ _).preimage (by fun_prop)).inter
      ((multiplicationGraph_closed σ _).preimage (by fun_prop)))

/-- Literal record shift with the sum of the two incoming overlaps. -/
def physicalShift (ν σ : Measure ℝ) (z : H ν) (v : H σ × H σ)
    (x : H ν × (H σ × H σ)) : H ν × (H σ × H σ) :=
  (x.1 + (SAQG.Release.Hilbert.overlap v.1 x.2.1 +
    SAQG.Release.Hilbert.overlap v.2 x.2.2) • z, x.2)

theorem physicalShift_continuous (ν σ : Measure ℝ) (z : H ν) (v : H σ × H σ) :
    Continuous (physicalShift ν σ z v) := by
  let f₁ := ContinuousLinearMap.fst ℂ (H σ) (H σ)
  let f₂ := ContinuousLinearMap.snd ℂ (H σ) (H σ)
  let ψ := (innerSL ℂ v.1).comp f₁ + (innerSL ℂ v.2).comp f₂
  have hψ : Continuous (fun x : H ν × (H σ × H σ) => ψ x.2) :=
    ψ.continuous.comp continuous_snd
  exact (continuous_fst.add (hψ.smul continuous_const)).prodMk continuous_snd

/-- Closed graph on the actual continuum after the real bounded record shift;
the form-to-self-adjoint-operator step is separate. -/
theorem shifted_energy_graph_closed (ν σ : Measure ℝ) (z : H ν) (v : H σ × H σ) :
    IsClosed ((fun x : (H ν × (H σ × H σ)) × _ =>
      (physicalShift ν σ z v x.1,x.2)) ⁻¹' diagonalEnergyGraph ν σ) :=
  (diagonalEnergyGraph_closed ν σ).preimage
    (((physicalShift_continuous ν σ z v).comp continuous_fst).prodMk continuous_snd)

#print axioms multiplicationGraph_closed
#print axioms diagonalEnergyGraph_closed
#print axioms shifted_energy_graph_closed
end
end SAQG.Release.RecordMassGraph
