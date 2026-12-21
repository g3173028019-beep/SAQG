import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! §19, main.tex 5817–5832 and 5865–5884. This is the rigid-gap
long-line spectral law only. The singular summands are genuinely zero
below their individual thresholds. The inertia integral is exact. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1000000

def rigidAxialLine (z s : ℝ) : ℝ :=
  if 4*z<s then (Real.sqrt (1-4*z/s))⁻¹ else 0

def rigidAxialInertiaKernel (z s : ℝ) : ℝ :=
  (Real.sqrt (1-4*z/s))⁻¹/s^2

private def axialInertiaPrimitive (z s : ℝ) : ℝ :=
  Real.sqrt (1-4*z/s)/(2*z)

theorem rigidAxialLine_nonnegative (z s : ℝ) : 0≤rigidAxialLine z s := by
  unfold rigidAxialLine
  split <;> positivity

theorem rigidAxialInertiaKernel_integral (z : ℝ) (hz : 0<z) :
    (∫ s in Ioi (4*z),rigidAxialInertiaKernel z s)=1/(2*z) := by
  let g := axialInertiaPrimitive z
  let a := 4*z
  have ha : 0<a := by dsimp only [a]; positivity
  have hcont : ContinuousWithinAt g (Ici a) a := by
    have hs : ContinuousAt (fun s : ℝ => 1-4*z/s) a :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id ha.ne')
    exact ((Real.continuous_sqrt.continuousAt.comp hs).div_const _).continuousWithinAt
  have hderiv : ∀ s∈Ioi a,HasDerivAt g (rigidAxialInertiaKernel z s) s := by
    intro s hs
    have hpos : 0<s := ha.trans hs
    have hR : 0<1-4*z/s := sub_pos.mpr ((div_lt_one₀ hpos).2 hs)
    have hF : HasDerivAt (fun u : ℝ => 1-4*z/u) (4*z/s^2) s := by
      convert (hasDerivAt_const s (1:ℝ)).sub
        ((hasDerivAt_const s (4*z)).div (hasDerivAt_id s) hpos.ne') using 1
      · rfl
      · simp [neg_div]
    change HasDerivAt (fun s => Real.sqrt (1-4*z/s)/(2*z)) (rigidAxialInertiaKernel z s) s
    convert (hF.sqrt hR.ne').div_const (2*z) using 1
    unfold rigidAxialInertiaKernel
    have hn := (Real.sqrt_pos.mpr hR).ne'
    field_simp [hz.ne',hpos.ne',hn]
    ring
  have hnonneg : ∀ s∈Ioi a,0≤rigidAxialInertiaKernel z s := by
    intro s hs
    unfold rigidAxialInertiaKernel
    positivity
  have hdiv : Tendsto (fun s : ℝ => 4*z/s) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      ((tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0)).const_mul (4*z))
  have harg : Tendsto (fun s : ℝ => 1-4*z/s) atTop (𝓝 1) := by
    simpa only [sub_zero] using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).sub hdiv)
  have htop : Tendsto g atTop (𝓝 (1/(2*z))) := by
    have he := Real.continuous_sqrt.continuousAt.tendsto.comp harg
    change Tendsto (fun s : ℝ => Real.sqrt (1-4*z/s)/(2*z)) atTop (𝓝 (1/(2*z)))
    simpa only [Real.sqrt_one,Function.comp_def] using he.div_const (2*z)
  have hzero : g a=0 := by
    unfold g axialInertiaPrimitive a
    rw [div_self (by positivity : 4*z≠0),sub_self,Real.sqrt_zero,zero_div]
  rw [show 4*z=a by rfl,integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg htop,hzero,sub_zero]

theorem rigidAxialInertia_line (z : ℝ) (hz : 0<z) :
    (∫ s in Ioi 0,rigidAxialLine z s/(2*Real.pi*s^2))=1/(4*Real.pi*z) := by
  let K := rigidAxialInertiaKernel z
  have ha : 0<4*z := by positivity
  have he : (fun s : ℝ => rigidAxialLine z s/(2*Real.pi*s^2))=
      (Ioi (4*z)).indicator (fun s => (2*Real.pi)⁻¹*K s) := by
    funext s
    by_cases hs : s∈Ioi (4*z)
    · rw [Set.indicator_of_mem hs]
      unfold rigidAxialLine K rigidAxialInertiaKernel
      rw [ite_eq_left (mem_Ioi.mp hs),div_mul_eq_div_div]
      ring
    · rw [Set.indicator_of_notMem hs]
      unfold rigidAxialLine
      rw [ite_eq_right (show ¬4*z<s from hs),zero_div]
  have hI : Ioi (4*z)⊆Ioi (0:ℝ) := fun s hs => ha.trans hs
  rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr hI,integral_const_mul]
  change (2*Real.pi)⁻¹*(∫ s in Ioi (4*z),rigidAxialInertiaKernel z s)=_
  rw [rigidAxialInertiaKernel_integral z hz]
  ring

def finiteRigidAxialSpectrum {I : Type} [Fintype I] (M a b : ℝ) (w z : I→ℝ) (s : ℝ) : ℝ :=
  M*a*b/(8*Real.pi)*∑ i,w i*rigidAxialLine (z i) s

theorem finiteRigidAxialSpectrum_true_inertia
    {I : Type} [Fintype I] (M a b : ℝ) (w z : I→ℝ) (hz : ∀ i,0<z i) :
    (∫ s in Ioi 0,finiteRigidAxialSpectrum M a b w z s/(2*Real.pi*s^2))=
      (M*a*b/(32*Real.pi^2))*∑ i,w i/(z i) := by
  let f := fun i s => rigidAxialLine (z i) s/(2*Real.pi*s^2)
  let C := M*a*b/(8*Real.pi)
  have hI (i : I) : Integrable (f i) (volume.restrict (Ioi (0:ℝ))) := by
    apply Integrable.of_integral_ne_zero
    change (∫ s in Ioi 0,rigidAxialLine (z i) s/(2*Real.pi*s^2))≠0
    rw [rigidAxialInertia_line _ (hz i)]
    have h := hz i
    exact (by positivity : 0<1/(4*Real.pi*z i)).ne'
  have hE (s : ℝ) : finiteRigidAxialSpectrum M a b w z s/(2*Real.pi*s^2)=
      C*∑ i,w i*f i s := by
    unfold finiteRigidAxialSpectrum C f
    rw [div_eq_mul_inv,mul_assoc,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hE]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hI i).const_mul _)]
  simp_rw [integral_const_mul]
  have hF (i : I) : (∫ s in Ioi 0,f i s)=1/(4*Real.pi*z i) :=
    rigidAxialInertia_line _ (hz i)
  simp_rw [hF,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [C]
  field_simp [Real.pi_ne_zero,(hz i).ne']
  ring

theorem finiteRigidAxialSpectrum_first_edge
    {I : Type} [Fintype I] (M a b : ℝ) (w z : I→ℝ) (i₀ : I)
    (h : ∀ i≠i₀,z i₀<z i) :
    ∀ᶠ s in 𝓝[>] (4*z i₀),
      finiteRigidAxialSpectrum M a b w z s=
        (M*a*b*w i₀/(8*Real.pi))*(Real.sqrt (1-(4*z i₀)/s))⁻¹ := by
  classical
  have hn : ∀ᶠ s in 𝓝[>] (4*z i₀),∀ i : I,i≠i₀ → s<4*z i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : i=i₀
    · exact Filter.Eventually.of_forall (fun s hs => (hs hi).elim)
    · have he : ∀ᶠ s in 𝓝 (4*z i₀),s<4*z i :=
        Iio_mem_nhds (mul_lt_mul_of_pos_left (h i hi) (by norm_num))
      exact (he.filter_mono nhdsWithin_le_nhds).mono fun s hs _ => hs
  have hAbove : ∀ᶠ s in 𝓝[>] (4*z i₀),s∈Ioi (4*z i₀) := self_mem_nhdsWithin
  filter_upwards [hn,hAbove] with s hs h0
  unfold finiteRigidAxialSpectrum
  rw [Finset.sum_eq_single i₀]
  · rw [rigidAxialLine,ite_eq_left (mem_Ioi.mp h0)]
    ring
  · intro j _ hj
    rw [rigidAxialLine,ite_eq_right (not_lt.mpr (hs j hj).le),mul_zero]
  · simp

#print axioms rigidAxialLine_nonnegative
#print axioms rigidAxialInertiaKernel_integral
#print axioms rigidAxialInertia_line
#print axioms finiteRigidAxialSpectrum_true_inertia
#print axioms finiteRigidAxialSpectrum_first_edge
end
end SAQG.Full.Dynamics.Fractions
