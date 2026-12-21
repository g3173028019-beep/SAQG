import Dynamics.FractionsMidpoint

/-! §19: two independent midpoint registers used on the very same
axial reciprocal compliance. Apply the verified one-dimensional bound
once before and once after taking the first register's midpoint law. -/
namespace SAQG.Full.Dynamics.Fractions
open Set MeasureTheory
open scoped Interval BigOperators
noncomputable section
set_option maxHeartbeats 1150000

theorem midpointFraction_mem_unit {d r : ℕ} (h : r<d) :
    midpointFraction d r∈Icc (0:ℝ) 1 := by
  have hd : 0<(d:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt h)
  have hr : (r:ℝ)+1≤(d:ℝ) := by exact_mod_cast h
  unfold midpointFraction
  exact ⟨by positivity,(div_le_one₀ hd).2 (by linarith)⟩

theorem reciprocal_unit_integral_log (c a : ℝ) (hc : 0<c) (ha : 0<a) :
    (∫ s in (0:ℝ)..1,reciprocalLoad c a s)=(Real.log (c+a)-Real.log c)/a := by
  let F := fun s : ℝ => Real.log (c+a*s)/a
  have hd : ∀ s∈uIcc (0:ℝ) 1,HasDerivAt F (reciprocalLoad c a s) s := by
    intro s hs
    have hs' : s∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hs
    have hn : 0≤s := hs'.1
    have hp : 0<c+a*s := add_pos_of_pos_of_nonneg hc (mul_nonneg ha.le hn)
    have h := ((Real.hasDerivAt_log hp.ne').comp s (((hasDerivAt_id s).const_mul a).const_add c)).div_const a
    convert h using 1
    · rfl
    · unfold reciprocalLoad
      field_simp [ha.ne',hp.ne']
  have hi : IntervalIntegrable (reciprocalLoad c a) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    unfold reciprocalLoad
    exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn).inv₀
      (fun s hs => (add_pos_of_pos_of_nonneg hc (mul_nonneg ha.le hs.1)).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [h]
  dsimp only [F]
  rw [mul_one,mul_zero,add_zero,sub_div]

def rigidProductReciprocal (w a b u v : ℝ) : ℝ := (w+a*u+b*v)⁻¹

def continuousTwoFractionResponse (w a b : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..1,∫ u in (0:ℝ)..1,rigidProductReciprocal w a b u v

def finiteTwoFractionResponse (dA dB : ℕ) (w a b : ℝ) : ℝ :=
  midpointAverage dA (fun u => midpointAverage dB (rigidProductReciprocal w a b u))

private theorem midpointAverage_bounds (d : ℕ) (hd : 0<d) (f : ℝ→ℝ) (l u : ℝ)
    (bound : ∀ r∈Finset.range d,l≤f (midpointFraction d r) ∧ f (midpointFraction d r)≤u) :
    l≤midpointAverage d f ∧ midpointAverage d f≤u := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hlo := Finset.sum_le_sum (fun r hr => (bound r hr).1)
  have hhi := Finset.sum_le_sum (fun r hr => (bound r hr).2)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hlo hhi
  unfold midpointAverage
  exact ⟨(le_div_iff₀ hdR).2 (by simpa only [mul_comm] using hlo),
    (div_le_iff₀ hdR).2 (by simpa only [mul_comm] using hhi)⟩

theorem original_two_fraction_midpoint_bounds
    (dA dB : ℕ) (hdA : 0<dA) (hdB : 0<dB) (w a b : ℝ)
    (hw : 0<w) (ha : 0<a) (hb : 0<b) :
    let E := continuousTwoFractionResponse w a b-finiteTwoFractionResponse dA dB w a b
    (a^2/(dA:ℝ)^2+b^2/(dB:ℝ)^2)/(12*(w+a+b)^3)≤E ∧
      E≤(a^2/(dA:ℝ)^2+b^2/(dB:ℝ)^2)/(12*w^3) := by
  intro E
  let W := w+a+b
  let f := rigidProductReciprocal w a b
  let I := fun v => ∫ u in (0:ℝ)..1,f u v
  let Q := fun v => midpointAverage dA (fun u => f u v)
  let J := fun u => ∫ v in (0:ℝ)..1,f u v
  let P := fun u => midpointAverage dB (f u)
  let loA := a^2/(12*(dA:ℝ)^2*W^3)
  let hiA := a^2/(12*(dA:ℝ)^2*w^3)
  let loB := b^2/(12*(dB:ℝ)^2*W^3)
  let hiB := b^2/(12*(dB:ℝ)^2*w^3)
  have hmass (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
      w≤w+a*u+b*v ∧ w+a*u+b*v≤W := by
    have hu' := mul_le_of_le_one_right ha.le hu.2
    have hv' := mul_le_of_le_one_right hb.le hv.2
    exact ⟨by linarith only [mul_nonneg ha.le hu.1,mul_nonneg hb.le hv.1],
      by dsimp only [W]; linarith only [hu',hv']⟩
  have hA (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : loA≤I v-Q v ∧ I v-Q v≤hiA := by
    have he : (fun u => f u v)=reciprocalLoad (w+b*v) a := by
      funext u
      unfold f rigidProductReciprocal reciprocalLoad
      rw [show w+a*u+b*v=w+b*v+a*u by ring]
    have hh := reciprocal_midpoint_bounds dA hdA (w+b*v) a w W hw (fun u hu => by
      rw [show w+b*v+a*u=w+a*u+b*v by ring]
      exact hmass u hu v hv)
    unfold I Q
    rw [he]
    exact hh
  have hB (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : loB≤J u-P u ∧ J u-P u≤hiB :=
    reciprocal_midpoint_bounds dB hdB (w+a*u) b w W hw (fun v hv => hmass u hu v hv)
  have hI : IntervalIntegrable I volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    have he (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : I v=
        (Real.log (w+b*v+a)-Real.log (w+b*v))/a := by
      have hp : 0<w+b*v := add_pos_of_pos_of_nonneg hw (mul_nonneg hb.le hv.1)
      unfold I
      have hh : (fun u => f u v)=reciprocalLoad (w+b*v) a := by
        funext u; unfold f rigidProductReciprocal reciprocalLoad
        rw [show w+a*u+b*v=w+b*v+a*u by ring]
      rw [hh,reciprocal_unit_integral_log _ a hp ha]
    refine ContinuousOn.congr ?_ he
    have hbase : Continuous (fun v : ℝ => w+b*v) := continuous_const.add (continuous_const.mul continuous_id)
    have hbase2 : Continuous (fun v : ℝ => w+b*v+a) := hbase.add continuous_const
    have h1 : ContinuousOn (fun v : ℝ => Real.log (w+b*v)) (Icc 0 1) := by
      intro v hv
      have hLog : ContinuousAt Real.log (w+b*v) :=
        Real.continuousAt_log (add_pos_of_pos_of_nonneg hw (mul_nonneg hb.le hv.1)).ne'
      have hv' : ContinuousAt (fun t : ℝ => w+b*t) v := hbase.continuousAt
      exact (ContinuousAt.comp' (f:=fun t : ℝ => w+b*t) (x:=v) hLog hv').continuousWithinAt
    have h2 : ContinuousOn (fun v : ℝ => Real.log (w+b*v+a)) (Icc 0 1) := by
      intro v hv
      have hLog : ContinuousAt Real.log (w+b*v+a) := Real.continuousAt_log
        (by have := mul_nonneg hb.le hv.1; positivity)
      have hv' : ContinuousAt (fun t : ℝ => w+b*t+a) v := hbase2.continuousAt
      exact (ContinuousAt.comp' (f:=fun t : ℝ => w+b*t+a) (x:=v) hLog hv').continuousWithinAt
    exact (h2.sub h1).div_const a
  have hQeach (r : ℕ) (hr : r∈Finset.range dA) :
      IntervalIntegrable (fun v => f (midpointFraction dA r) v) volume 0 1 := by
    have hs := midpointFraction_mem_unit (Finset.mem_range.mp hr)
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    unfold f rigidProductReciprocal
    exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.inv₀
      (fun v hv => (hw.trans_le (hmass (midpointFraction dA r) hs v hv).1).ne')
  have hQ : IntervalIntegrable Q volume 0 1 := by
    unfold Q midpointAverage
    simp_rw [div_eq_mul_inv]
    have h := IntervalIntegrable.sum (Finset.range dA) hQeach
    have he : (∑ r∈Finset.range dA, (fun v => f (midpointFraction dA r) v)) =
        (fun v => ∑ r∈Finset.range dA, f (midpointFraction dA r) v) := by
      funext v
      simp only [Finset.sum_apply]
    rw [he] at h
    exact h.mul_const _
  have hIntQ : (∫ v in (0:ℝ)..1,Q v)=midpointAverage dA J := by
    unfold Q midpointAverage
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_finsetSum (fun r hr => hQeach r hr)]
  have hlo : loA≤∫ v in (0:ℝ)..1,(I v-Q v) := by
    have H := intervalIntegral.integral_mono_on (a:=0) (b:=1) zero_le_one
      (continuous_const.intervalIntegrable 0 1) (hI.sub hQ) (fun v hv => (hA v hv).1)
    simpa using H
  have hhi : (∫ v in (0:ℝ)..1,(I v-Q v))≤hiA := by
    have H := intervalIntegral.integral_mono_on (a:=0) (b:=1) zero_le_one
      (hI.sub hQ) (continuous_const.intervalIntegrable 0 1) (fun v hv => (hA v hv).2)
    simpa using H
  have hBA := midpointAverage_bounds dA hdA (fun u => J u-P u) loB hiB
    (fun r hr => hB _ (midpointFraction_mem_unit (Finset.mem_range.mp hr)))
  have hE : E=(∫ v in (0:ℝ)..1,(I v-Q v))+midpointAverage dA (fun u => J u-P u) := by
    rw [intervalIntegral.integral_sub hI hQ,hIntQ]
    unfold E continuousTwoFractionResponse finiteTwoFractionResponse
    change (∫ v in (0:ℝ)..1,I v)-midpointAverage dA P=
      (∫ v in (0:ℝ)..1,I v)-midpointAverage dA J+midpointAverage dA (fun u => J u-P u)
    simp only [midpointAverage,Finset.sum_sub_distrib,sub_div]
    abel
  rw [hE]
  have hda : (dA:ℝ)≠0 := by exact_mod_cast hdA.ne'
  have hdb : (dB:ℝ)≠0 := by exact_mod_cast hdB.ne'
  have hW : w+a+b≠0 := by positivity
  refine ⟨?_,?_⟩
  · convert add_le_add hlo hBA.1 using 1
    dsimp only [loA,loB,W]
    field_simp [hda,hdb,hW]
  · convert add_le_add hhi hBA.2 using 1
    dsimp only [hiA,hiB]
    field_simp [hda,hdb,hw.ne']

#print axioms midpointFraction_mem_unit
#print axioms reciprocal_unit_integral_log
#print axioms original_two_fraction_midpoint_bounds
end
end SAQG.Full.Dynamics.Fractions
