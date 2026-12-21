import Gravity.Section27BoxPoincare
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Local two-coordinate Dirichlet estimate for an actual flat rectangular
chart in the §27 atlas construction. This is not the closed-surface
coercivity assertion; that additionally requires chart comparison and
overlap chains on the measured quiet metric. -/
namespace SAQG.Full.Gravity.ProductScreen.LocalPoincare
open Set MeasureTheory intervalIntegral
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem line_variance_from_pair
    {a b C : ℝ} (hab : a<b) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b))
    (hPair : ∀ x∈Icc a b, ∀ y∈Icc a b, (f x-f y)^2≤C) :
    (∫ x in a..b,(f x-lineMean a b f)^2)≤(b-a)*C := by
  let m := lineMean a b f
  have hL : 0<b-a := sub_pos.mpr hab
  have hbound : ∀ x∈Icc a b, (f x-m)^2≤C := by
    intro x hx
    let d (y : ℝ) := f x-f y
    have hd : ContinuousOn d (Icc a b) := continuousOn_const.sub hf
    have hD' : (∫ t in a..b,d t)=(b-a)*(f x-m) := by
      unfold d
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hf.intervalIntegrable_of_Icc (μ:=volume) hab.le),
        intervalIntegral.integral_const,smul_eq_mul,mul_sub,mul_comm (b-a) m]
      unfold m lineMean
      rw [div_mul_cancel₀ _ hL.ne']
    have hCs := interval_integral_real_cauchy hab.le d hd
    rw [hD'] at hCs
    have hpair : (∫ t in a..b,(d t)^2)≤(b-a)*C := by
      rw [←smul_eq_mul,←intervalIntegral.integral_const]
      exact integral_mono_on hab.le ((hd.pow 2).intervalIntegrable_of_Icc (μ:=volume) hab.le)
        intervalIntegrable_const (hPair x hx)
    have H := hCs.trans (mul_le_mul_of_nonneg_left hpair hL.le)
    have H' : (b-a)^2*(f x-m)^2≤(b-a)^2*C := by nlinarith only [H]
    exact le_of_mul_le_mul_left H' (sq_pos_of_pos hL)
  rw [←smul_eq_mul,←intervalIntegral.integral_const]
  exact integral_mono_on hab.le (((hf.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc
    (μ:=volume) hab.le) intervalIntegrable_const hbound

private theorem continuous_box_inner (f : ℝ×ℝ→ℝ) (hf : Continuous f) (a b : ℝ) :
    Continuous (fun y => ∫ x in a..b,f (x,y)) :=
  continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun y x => f (x,y)) (μ:=volume) (hf.comp continuous_swap) a b

private theorem continuous_box_inner_flip (f : ℝ×ℝ→ℝ) (hf : Continuous f) (c d : ℝ) :
    Continuous (fun x => ∫ y in c..d,f (x,y)) :=
  continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun x y => f (x,y)) (μ:=volume) hf c d

private theorem continuous_box_fubini (f : ℝ×ℝ→ℝ) (hf : Continuous f)
    {a b c d : ℝ} (hab : a≤b) (hcd : c≤d) :
    (∫ x in a..b,∫ y in c..d,f (x,y))=(∫ y in c..d,∫ x in a..b,f (x,y)) := by
  apply intervalIntegral_intervalIntegral_swap
  rw [uIoc_of_le hab,uIoc_of_le hcd]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

def rectangleMean (a b c d : ℝ) (f : ℝ×ℝ → ℝ) : ℝ :=
  lineMean c d (fun y => lineMean a b (fun x => f (x,y)))

/-- An honest flat rectangle with its ordinary two coordinate derivatives.
The same measured function supplies both slice derivatives and the area mean.
The coefficient 2 is from the two-slice estimate, not a spectral optimality
claim. -/
theorem actual_rectangle_poincare
    {a b c d : ℝ} (hab : a<b) (hcd : c<d)
    (f gx gy : ℝ×ℝ→ℝ) (hf : Continuous f) (hgx : Continuous gx) (hgy : Continuous gy)
    (hDx : ∀ x∈Icc a b, ∀ y∈Icc c d, HasDerivAt (fun z=>f (z,y)) (gx (x,y)) x)
    (hDy : ∀ x∈Icc a b, ∀ y∈Icc c d, HasDerivAt (fun z=>f (x,z)) (gy (x,y)) y) :
    (∫ y in c..d,∫ x in a..b,(f (x,y)-rectangleMean a b c d f)^2) ≤
    2*(b-a)^2*(∫ y in c..d,∫ x in a..b,(gx (x,y))^2)+
    2*(d-c)^2*(∫ y in c..d,∫ x in a..b,(gy (x,y))^2) := by
  let lx := b-a
  let ly := d-c
  let A (y : ℝ) := lineMean a b (fun x=>f (x,y))
  let M := rectangleMean a b c d f
  let Ex (y : ℝ) := ∫ x in a..b,(gx (x,y))^2
  let EY (x : ℝ) := ∫ y in c..d,(gy (x,y))^2
  let Ey := ∫ y in c..d,∫ x in a..b,(gy (x,y))^2
  have hlx : 0<lx := sub_pos.mpr hab
  have hly : 0<ly := sub_pos.mpr hcd
  have hEx : Continuous Ex := continuous_box_inner _ (hgx.pow 2) a b
  have hEY : Continuous EY := continuous_box_inner_flip _ (hgy.pow 2) c d
  have hFub : (∫ x in a..b,EY x)=Ey := continuous_box_fubini _ (hgy.pow 2) hab.le hcd.le
  have hA : Continuous A := (continuous_box_inner f hf a b).div_const lx
  have hPair : ∀ s∈Icc c d, ∀ t∈Icc c d, (A s-A t)^2≤ly*Ey/lx := by
    intro s hs t ht
    let k (x : ℝ) := f (x,s)-f (x,t)
    have hfs : Continuous (fun x=>f (x,s)) :=
      hf.comp (continuous_id.prodMk continuous_const)
    have hft : Continuous (fun x=>f (x,t)) :=
      hf.comp (continuous_id.prodMk continuous_const)
    have hk : Continuous k := hfs.sub hft
    have hkmean : (∫ x in a..b,k x)=lx*(A s-A t) := by
      unfold k A lineMean
      rw [intervalIntegral.integral_sub (hfs.intervalIntegrable (μ:=volume) _ _)
        (hft.intervalIntegrable (μ:=volume) _ _)]
      change _=lx*((∫ x in a..b,f (x,s))/lx-(∫ x in a..b,f (x,t))/lx)
      rw [mul_sub, mul_div_cancel₀ _ hlx.ne',mul_div_cancel₀ _ hlx.ne']
    have hpoint : ∀ x∈Icc a b, (k x)^2≤ly*EY x := by
      intro x hx
      exact actual_interval_pair_from_derivative hcd.le hs ht (fun y=>f (x,y))
        (fun y=>gy (x,y)) (hgy.comp (continuous_const.prodMk continuous_id)).continuousOn
        (hDy x hx)
    have hI : (∫ x in a..b,(k x)^2)≤ly*Ey := by
      rw [←hFub,←intervalIntegral.integral_const_mul]
      exact integral_mono_on hab.le ((hk.pow 2).intervalIntegrable (μ:=volume) _ _)
        ((hEY.const_mul ly).intervalIntegrable (μ:=volume) _ _) hpoint
    have h := (interval_integral_real_cauchy hab.le k hk.continuousOn).trans
      (mul_le_mul_of_nonneg_left hI hlx.le)
    change (∫ x in a..b,k x)^2≤lx*(ly*Ey) at h
    rw [hkmean] at h
    have h' : lx*(lx*(A s-A t)^2)≤lx*(ly*Ey) := by nlinarith only [h]
    have h'' : lx*(A s-A t)^2≤ly*Ey := le_of_mul_le_mul_left h' hlx
    apply (le_div_iff₀ hlx).mpr
    simpa only [mul_comm ((A s-A t)^2) lx] using h''
  have hVert : (∫ y in c..d,(A y-M)^2)≤ly*(ly*Ey/lx) :=
    line_variance_from_pair hcd A hA.continuousOn hPair
  have hHorz : ∀ y∈Icc c d, (∫ x in a..b,(f (x,y)-A y)^2)≤lx^2*Ex y := by
    intro y hy
    exact actual_interval_poincare hab (fun x=>f (x,y)) (fun x=>gx (x,y))
      (hf.comp (continuous_id.prodMk continuous_const)).continuousOn
      (hgx.comp (continuous_id.prodMk continuous_const)).continuousOn (fun x hx=>hDx x hx y hy)
  have hF : ∀ y∈Icc c d,
      (∫ x in a..b,(f (x,y)-M)^2)≤2*lx^2*Ex y+2*lx*(A y-M)^2 := by
    intro y hy
    have hfy := hf.comp (continuous_id.prodMk (continuous_const (y:=y)))
    have hℓ : Continuous (fun x => (f (x,y)-M)^2) := (hfy.sub continuous_const).pow 2
    have hr1 : Continuous (fun x => 2*(f (x,y)-A y)^2) :=
      ((hfy.sub continuous_const).pow 2).const_mul _
    have h := integral_mono_on hab.le (hℓ.intervalIntegrable (μ:=volume) _ _)
      ((hr1.add continuous_const).intervalIntegrable (μ:=volume) _ _)
      (g:=fun x=>2*(f (x,y)-A y)^2+2*(A y-M)^2)
      (fun x _ => by nlinarith only [sq_nonneg ((f (x,y)-A y)-(A y-M))])
    rw [intervalIntegral.integral_add (hr1.intervalIntegrable (μ:=volume) _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,smul_eq_mul] at h
    have h' := hHorz y hy
    change (∫ x in a..b,(f (x,y)-M)^2)≤_ at h
    exact h.trans (by change 2*(∫ x in a..b,(f (x,y)-A y)^2)+lx*(2*(A y-M)^2)≤_
                      nlinarith only [h'])
  have Hf : Continuous (fun y=>∫ x in a..b,(f (x,y)-M)^2) :=
    continuous_box_inner _ ((hf.sub continuous_const).pow 2) a b
  have Hr1 : Continuous (fun y=>2*lx^2*Ex y) := hEx.const_mul _
  have Hr2 : Continuous (fun y=>2*lx*(A y-M)^2) := ((hA.sub continuous_const).pow 2).const_mul _
  have H := integral_mono_on hcd.le (Hf.intervalIntegrable (μ:=volume) _ _)
    ((Hr1.add Hr2).intervalIntegrable (μ:=volume) _ _) hF
  change (∫ y in c..d,∫ x in a..b,(f (x,y)-M)^2) ≤
    (∫ y in c..d,2*lx^2*Ex y+2*lx*(A y-M)^2) at H
  rw [intervalIntegral.integral_add (Hr1.intervalIntegrable (μ:=volume) _ _)
    (Hr2.intervalIntegrable (μ:=volume) _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at H
  change _≤2*lx^2*(∫ y in c..d,Ex y)+2*ly^2*Ey
  have hC := mul_le_mul_of_nonneg_left hVert (show 0≤2*lx by positivity)
  have he : 2*lx*(ly*(ly*Ey/lx))=2*ly^2*Ey := by field_simp
  rw [he] at hC
  exact H.trans (add_le_add_right hC _)

#print axioms line_variance_from_pair
#print axioms actual_rectangle_poincare
end
end SAQG.Full.Gravity.ProductScreen.LocalPoincare
