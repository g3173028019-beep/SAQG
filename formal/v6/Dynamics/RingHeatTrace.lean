import Dynamics.RingDuhamel

/-! At each proper time, the four signed traces of the original
affine finite matrix are exactly a double load integral of their
rank-one Duhamel product. -/
noncomputable section
open MeasureTheory NormedSpace SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def loadedHeatTrace (S : SpectralPort ι) (t c : ℝ) : ℝ :=
  Matrix.trace (exp ((-t) • loadedSquaredMass S c))

def loadedHeatPortTest (S : SpectralPort ι) (t c : ℝ) : ℝ :=
  spectralColumn S ⬝ᵥ (exp ((-t) • loadedSquaredMass S c)) *ᵥ spectralColumn S

def loadedHeatTrace4 (S : SpectralPort ι) (t x a b : ℝ) : ℝ :=
  loadedHeatTrace S t x + loadedHeatTrace S t (x+a+b) -
    loadedHeatTrace S t (x+a) - loadedHeatTrace S t (x+b)

def loadedHeatResponse (S : SpectralPort ι) (t c : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1,
    loadedHeatPortTest S ((1-u)*t) c * loadedHeatPortTest S (u*t) c

theorem loadedHeatPortTest_joint_continuous (S : SpectralPort ι) :
    Continuous (fun q : ℝ×ℝ => loadedHeatPortTest S q.1 q.2) := by
  have hc : Continuous (exp : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
    continuous_iff_continuousAt.2 (fun z => (exp_analytic (𝕂:=ℝ) z).continuousAt)
  let D0 := Matrix.diagonal (fun i => S.mass i^2)
  let V := Matrix.vecMulVec (spectralColumn S) (spectralColumn S)
  have hD : Continuous (fun q : ℝ×ℝ => D0+q.2 • V) :=
    continuous_const.add (continuous_snd.smul continuous_const)
  have hE : Continuous (fun q : ℝ×ℝ => exp ((-q.1) • (D0+q.2 • V))) :=
    hc.comp (continuous_fst.neg.smul hD)
  exact continuous_const.dotProduct (hE.matrix_mulVec continuous_const)

private theorem heatProductIntegral_continuous
    (G : ℝ×ℝ → ℝ) (hG : Continuous G) (t : ℝ) :
    Continuous (fun c : ℝ => ∫ u in (0:ℝ)..1, G ((1-u)*t,c)*G (u*t,c)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
  let φ : ℝ×ℝ → ℝ×ℝ := fun q => ((1-q.2)*t,q.1)
  let ψ : ℝ×ℝ → ℝ×ℝ := fun q => (q.2*t,q.1)
  have ha : Continuous φ := by unfold φ; fun_prop
  have hb : Continuous ψ := by unfold ψ; fun_prop
  have hL : Continuous (G ∘ φ) := hG.comp ha
  have hR : Continuous (G ∘ ψ) := hG.comp hb
  change Continuous (fun q : ℝ×ℝ => G ((1-q.2)*t,q.1)*G (q.2*t,q.1))
  simpa only [Function.comp_def,Pi.mul_def,φ,ψ] using hL.mul hR

theorem loadedHeatResponse_continuous (S : SpectralPort ι) (t : ℝ) :
    Continuous (loadedHeatResponse S t) :=
  heatProductIntegral_continuous _ (loadedHeatPortTest_joint_continuous S) t

/-- Exact rectangular identity, not a divided difference inserted
as an extra axiom. Fixed t and arbitrary real load offsets here use
only the affine finite matrix; identification to the physical
loaded measure below uses its nonnegative-loading domain. -/
theorem loadedHeatTrace4_rectangular (S : SpectralPort ι) (t x a b : ℝ) :
    loadedHeatTrace4 S t x a b = t^2 *
      ∫ u in (0:ℝ)..a, ∫ v in (0:ℝ)..b, loadedHeatResponse S t (x+u+v) := by
  let g := loadedHeatTrace S t
  let p := deriv g
  let h := loadedHeatResponse S t
  have hp (c : ℝ) : HasDerivAt p (t^2*h c) c :=
    loadedTrace_second_deriv S t c
  have hg (c : ℝ) : HasDerivAt g (p c) c :=
    (loadedTrace_first_deriv S t c).differentiableAt.hasDerivAt
  have hpc : Continuous p := continuous_iff_continuousAt.2 (fun c => (hp c).continuousAt)
  have hhc : Continuous h := loadedHeatResponse_continuous S t
  have FT1 (y A : ℝ) : (∫ u in (0:ℝ)..A, p (y+u)) = g (y+A)-g y := by
    have hd (u : ℝ) : HasDerivAt (fun z => g (y+z)) (p (y+u)) u := by
      simpa only [Function.comp_def,mul_one] using (hg (y+u)).comp u ((hasDerivAt_id u).const_add y)
    simpa only [add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hd u) ((hpc.comp (continuous_const.add continuous_id)).intervalIntegrable 0 A)
  have FT2 (y A : ℝ) : (∫ u in (0:ℝ)..A, t^2*h (y+u)) = p (y+A)-p y := by
    have hd (u : ℝ) : HasDerivAt (fun z => p (y+z)) (t^2*h (y+u)) u := by
      simpa only [Function.comp_def,mul_one] using (hp (y+u)).comp u ((hasDerivAt_id u).const_add y)
    simpa only [add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hd u)
      ((continuous_const.mul (hhc.comp (continuous_const.add continuous_id))).intervalIntegrable 0 A)
  have H1 : IntervalIntegrable (fun u => p (x+b+u)) volume 0 a :=
    (hpc.comp (continuous_const.add continuous_id)).intervalIntegrable 0 a
  have H2 : IntervalIntegrable (fun u => p (x+u)) volume 0 a :=
    (hpc.comp (continuous_const.add continuous_id)).intervalIntegrable 0 a
  change g x+g (x+a+b)-g (x+a)-g (x+b) = _
  calc
    _ = (g (x+b+a)-g (x+b))-(g (x+a)-g x) := by
      rw [show x+b+a=x+a+b by ring]
      ring
    _ = ∫ u in (0:ℝ)..a, p (x+b+u)-p (x+u) := by
      rw [intervalIntegral.integral_sub H1 H2,FT1,FT1]
    _ = _ := by
      simp_rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      rw [FT2]
      rw [show x+b+u=x+u+b by ring]

theorem loadedHeatResponse_expanded (S : SpectralPort ι) (t c : ℝ) (hc : 0 ≤ c) :
    loadedHeatResponse S t c = ∫ u in (0:ℝ)..1,
      (∑ i, (loadedPort S c hc).p i * Real.exp (-((1-u)*t)*(loadedPort S c hc).mass i)) *
      (∑ j, (loadedPort S c hc).p j * Real.exp (-(u*t)*(loadedPort S c hc).mass j)) := by
  simp only [loadedHeatResponse,loadedHeatPortTest,loaded_heat_port S c _ hc]

#print axioms loadedHeatTrace4_rectangular
#print axioms loadedHeatResponse_expanded
end SAQG.Full.Dynamics
