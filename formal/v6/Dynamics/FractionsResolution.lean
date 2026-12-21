import Dynamics.FractionsProductMidpoint
import Dynamics.FractionsGuideSupport

/-! §19, equation exp:bounds. The same two independent readouts are
used in the rigid response; the true bottom atom stays exact. The
only comparison input on the support rule is its pointwise resolvent
quadrature error, provided separately by the measured Jacobi theorem. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1250000

def twoMidpointAverage (dA dB : ℕ) (f : ℝ→ℝ→ℝ) : ℝ :=
  midpointAverage dA (fun u => midpointAverage dB (f u))

private theorem midpointAverage_error (d : ℕ) (hd : 0<d)
    (f g : ℝ→ℝ) (B : ℝ) (h : ∀ u∈Icc (0:ℝ) 1,0≤f u-g u ∧ f u-g u≤B) :
    0≤midpointAverage d f-midpointAverage d g ∧ midpointAverage d f-midpointAverage d g≤B := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hN : 0≤∑ r ∈ Finset.range d,(f (midpointFraction d r)-g (midpointFraction d r)) :=
    Finset.sum_nonneg (fun r hr => (h _ (midpointFraction_mem_unit (Finset.mem_range.mp hr))).1)
  have hL : (∑ r ∈ Finset.range d,(f (midpointFraction d r)-g (midpointFraction d r)))≤
      ∑ _ ∈ Finset.range d,B :=
    Finset.sum_le_sum (fun r hr => (h _ (midpointFraction_mem_unit (Finset.mem_range.mp hr))).2)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hL
  unfold midpointAverage
  rw [←sub_div,←Finset.sum_sub_distrib]
  exact ⟨div_nonneg hN hdR.le,(div_le_iff₀ hdR).2 (by simpa only [mul_comm] using hL)⟩

theorem exact_twoMidpoint_support_error (dA dB : ℕ) (hdA : 0<dA) (hdB : 0<dB)
    (f g : ℝ→ℝ→ℝ) (B : ℝ)
    (h : ∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,0≤f u v-g u v ∧ f u v-g u v≤B) :
    0≤twoMidpointAverage dA dB f-twoMidpointAverage dA dB g ∧
      twoMidpointAverage dA dB f-twoMidpointAverage dA dB g≤B :=
  midpointAverage_error dA hdA _ _ B (fun u hu => midpointAverage_error dB hdB (f u) (g u) B (h u hu))

private theorem integrate_midpoint_average
    {μ : Measure ℝ} (d : ℕ) (f : ℝ→ℝ→ℝ)
    (h : ∀ r∈Finset.range d,Integrable (fun y => f (midpointFraction d r) y) μ) :
    (∫ y,midpointAverage d (fun u => f u y) ∂μ)=
      midpointAverage d (fun u => ∫ y,f u y ∂μ) := by
  unfold midpointAverage
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const,integral_finsetSum _ h]

private theorem integrable_midpoint_average
    {μ : Measure ℝ} (d : ℕ) (f : ℝ→ℝ→ℝ)
    (h : ∀ r∈Finset.range d,Integrable (fun y => f (midpointFraction d r) y) μ) :
    Integrable (fun y => midpointAverage d (fun u => f u y)) μ := by
  unfold midpointAverage
  simp_rw [div_eq_mul_inv]
  exact (integrable_finsetSum _ h).mul_const _

theorem original_rigid_positive_resolution_bound
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (y₀ x a b p₀ ζ₀ : ℝ)
    (dA dB R : ℕ) (hdA : 0<dA) (hdB : 0<dB)
    (hw : 0<y₀+x) (ha : 0<a) (hb : 0<b) (hp : 0<p₀) (hp₁ : p₀≤1)
    (support : ∀ᵐ y ∂μ,y₀≤y)
    (cover : Integrable (fun y => continuousTwoFractionResponse (y+x) a b) μ)
    (rigidFinite : ℝ→ℝ)
    (quadrature : ∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,
      let exactVal := ∫ y,rigidProductReciprocal (y+x) a b u v ∂μ
      0≤exactVal-rigidFinite (x+a*u+b*v) ∧
        exactVal-rigidFinite (x+a*u+b*v)≤ζ₀^(2*R-1)/(y₀+x)) :
    let Fspec := p₀*continuousTwoFractionResponse (y₀+x) a b+
      (1-p₀)*(∫ y,continuousTwoFractionResponse (y+x) a b ∂μ)
    let Fd := p₀*finiteTwoFractionResponse dA dB (y₀+x) a b+
      (1-p₀)*twoMidpointAverage dA dB (fun u v => rigidFinite (x+a*u+b*v))
    0<Fspec-Fd ∧
    Fspec-Fd≤(a^2/(dA:ℝ)^2+b^2/(dB:ℝ)^2)/(12*(y₀+x)^3)+
      (1-p₀)*ζ₀^(2*R-1)/(y₀+x) ∧
    p₀*(a^2/(dA:ℝ)^2+b^2/(dB:ℝ)^2)/(12*(y₀+x+a+b)^3)≤Fspec-Fd := by
  intro Fspec Fd
  let w := y₀+x
  let V := a^2/(dA:ℝ)^2+b^2/(dB:ℝ)^2
  let lo := V/(12*(w+a+b)^3)
  let hi := V/(12*w^3)
  let s := ζ₀^(2*R-1)/w
  let C := fun y => continuousTwoFractionResponse (y+x) a b
  let F := fun y => finiteTwoFractionResponse dA dB (y+x) a b
  let full := fun u v => ∫ y,rigidProductReciprocal (y+x) a b u v ∂μ
  let cut := fun u v => rigidFinite (x+a*u+b*v)
  have hZ : 0<V := by
    have hA : 0<(dA:ℝ) := by exact_mod_cast hdA
    have hB : 0<(dB:ℝ) := by exact_mod_cast hdB
    dsimp only [V]
    positivity
  have hL : 0<lo := by dsimp only [lo]; positivity
  have hAtom : lo≤C y₀-F y₀ ∧ C y₀-F y₀≤hi :=
    original_two_fraction_midpoint_bounds dA dB hdA hdB w a b hw ha hb
  have hRes : 0≤ᵐ[μ] (fun y => C y-F y) := support.mono (fun y hy => by
    have hwy : 0<y+x := by linarith only [hw,hy]
    have H := original_two_fraction_midpoint_bounds dA dB hdA hdB (y+x) a b hwy ha hb
    exact (by positivity : 0≤(a^2/(dA:ℝ)^2+b^2/(dB:ℝ)^2)/(12*(y+x+a+b)^3)).trans H.1)
  have hUres : (fun y => C y-F y)≤ᵐ[μ] (fun _ => hi) := support.mono (fun y hy => by
    have hwy : 0<y+x := by linarith only [hw,hy]
    have H := original_two_fraction_midpoint_bounds dA dB hdA hdB (y+x) a b hwy ha hb
    apply H.2.trans
    exact div_le_div_of_nonneg_left hZ.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le (by linarith only [hy]) 3) (by norm_num)))
  have hRec (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
      Integrable (fun y => rigidProductReciprocal (y+x) a b u v) μ := by
    unfold rigidProductReciprocal
    have H : Measurable (fun y : ℝ => (y+x+a*u+b*v)⁻¹) :=
      (((measurable_id.add_const x).add_const (a*u)).add_const (b*v)).inv
    apply Integrable.of_bound H.aestronglyMeasurable w⁻¹
    filter_upwards [support] with y hy
    have W : w≤y+x+a*u+b*v := by
      dsimp only [w]
      linarith only [hy,mul_nonneg ha.le hu.1,mul_nonneg hb.le hv.1]
    exact (by
      rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hw.le.trans W))]
      exact (inv_le_inv₀ (hw.trans_le W) hw).2 W)
  have hIFu (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      Integrable (fun y => midpointAverage dB (rigidProductReciprocal (y+x) a b u)) μ :=
    integrable_midpoint_average dB (fun v y => rigidProductReciprocal (y+x) a b u v)
      (fun j hj => hRec u hu _ (midpointFraction_mem_unit (Finset.mem_range.mp hj)))
  have hIF : Integrable F μ :=
    integrable_midpoint_average dA (fun u y => midpointAverage dB (rigidProductReciprocal (y+x) a b u))
      (fun j hj => hIFu _ (midpointFraction_mem_unit (Finset.mem_range.mp hj)))
  have hMix : (∫ y,F y ∂μ)=twoMidpointAverage dA dB full := by
    change (∫ y,midpointAverage dA (fun u => midpointAverage dB (rigidProductReciprocal (y+x) a b u)) ∂μ)=_
    rw [integrate_midpoint_average dA _ (fun j hj => hIFu _ (midpointFraction_mem_unit (Finset.mem_range.mp hj)))]
    unfold twoMidpointAverage midpointAverage
    apply congrArg (fun x : ℝ => x/(dA:ℝ))
    apply Finset.sum_congr rfl
    intro j hj
    exact integrate_midpoint_average dB (fun v y => rigidProductReciprocal (y+x) a b (midpointFraction dA j) v)
      (fun k hk => hRec _ (midpointFraction_mem_unit (Finset.mem_range.mp hj))
        _ (midpointFraction_mem_unit (Finset.mem_range.mp hk)))
  have hSupper : (∫ y,C y-F y ∂μ)≤hi := by
    have H := integral_mono_ae (cover.sub hIF) (integrable_const hi) hUres
    simpa only [integral_const,probReal_univ,one_smul,Pi.sub_apply,C] using H
  have hSnon : 0≤∫ y,C y-F y ∂μ := integral_nonneg_of_ae hRes
  have hC := exact_twoMidpoint_support_error dA dB hdA hdB full cut s quadrature
  have hD : Fspec-Fd=p₀*(C y₀-F y₀)+
      (1-p₀)*(∫ y,C y-F y ∂μ)+(1-p₀)*(twoMidpointAverage dA dB full-twoMidpointAverage dA dB cut) := by
    rw [integral_sub cover hIF,hMix]
    dsimp only [Fspec,Fd,C,F,cut]
    ring
  rw [hD]
  have hr : 0≤1-p₀ := sub_nonneg.mpr hp₁
  have h1 := mul_le_mul_of_nonneg_left hAtom.1 hp.le
  have h2 := mul_le_mul_of_nonneg_left hAtom.2 hp.le
  have h3 := mul_le_mul_of_nonneg_left hSupper hr
  have h4 := mul_le_mul_of_nonneg_left hC.2 hr
  have h5 := mul_nonneg hr hSnon
  have h6 := mul_nonneg hr hC.1
  have hlo : p₀*lo≤p₀*(C y₀-F y₀)+(1-p₀)*(∫ y,C y-F y ∂μ)+
      (1-p₀)*(twoMidpointAverage dA dB full-twoMidpointAverage dA dB cut) := by linarith only [h1,h5,h6]
  refine ⟨(mul_pos hp hL).trans_le hlo,?_,?_⟩
  · change _≤hi+((1-p₀)*ζ₀^(2*R-1))/w
    rw [mul_div_assoc (1-p₀)]
    change _≤(1-p₀)*s at h4
    linarith only [h2,h3,h4]
  · exact (by dsimp only [lo,V,w]; ring : _=p₀*lo).trans_le hlo

#print axioms exact_twoMidpoint_support_error
#print axioms original_rigid_positive_resolution_bound
end
end SAQG.Full.Dynamics.Fractions
