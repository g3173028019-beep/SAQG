import Release.Section33PhysicalClampedDensity

/-! Explicit local uniform Lipschitz and amplitude controls on the
physical clamped density; no analyticity or global contour assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredRealBoundary
open SAQG.Release.MeasuredAllTimelike SAQG.Release.MeasuredOpticalFromRegularity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem abs_product_difference (a b c d : ℝ) :
    |a*b-c*d|≤|a-c| *|b|+|c| *|b-d| := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  simpa only [abs_mul] using abs_add_le ((a-c)*b) (c*(b-d))

private theorem inverse_lipschitz_on_margin {a b c : ℝ} (hc : 0<c) (ha : c≤a) (hb : c≤b) :
    |a⁻¹-b⁻¹|≤(c^2)⁻¹*|a-b| := by
  have A := hc.trans_le ha
  have B := hc.trans_le hb
  have E : a⁻¹-b⁻¹=(b-a)/(a*b) := by field_simp [A.ne',B.ne']
  rw [E,abs_div,abs_of_pos (mul_pos A B),abs_sub_comm,←div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (by simpa only [pow_two] using mul_le_mul ha hb hc.le A.le)

private theorem inverse_norm_on_margin {a c : ℝ} (hc : 0<c) (ha : c≤a) :
    |a⁻¹|≤c⁻¹ := by
  rw [abs_inv,abs_of_pos (hc.trans_le ha)]
  exact inv_anti₀ hc ha

theorem actual_clamped_density_uniform_controls (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) :
    let p := clampedRepresentative S x a b
    ∃ B≥0, ∃ L≥0, (∀ y,|p y|≤B) ∧
      ∀ s y : ℝ, |y-s|<1 → |p y-p s|≤L*|y-s| := by
  intro p
  let lo := 4*lowest S x
  let U := MixedKernelLog.ceilingMass S (x+a+b)
  let μ := actualSamples S x a b
  let D := μ.real univ
  have D0 : 0≤D := ENNReal.toReal_nonneg
  have lo0 : 0<lo := by
    unfold lo
    rw [lowest_eq S x hx]
    positivity [(loadedPort S x hx).positive (firstIndex S x hx)]
  have U0 : 0<U := by
    have A : 0≤∑ i,S.mass i^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
    unfold U MixedKernelLog.ceilingMass
    linarith
  let T := max (max 3 (16*U+2)) (lo+2)
  have t3 : 3≤T := (le_max_left (3:ℝ) (16*U+2)).trans (le_max_left _ _)
  have tU : 16*U+2≤T := (le_max_right (3:ℝ) (16*U+2)).trans (le_max_left _ _)
  have tlo : lo+2≤T := le_max_right _ _
  let R := highWeight U μ
  have Rb (y : ℝ) : |R y|≤4*D := by
    obtain ⟨H0,H1⟩ := highWeight_bounds U0 μ y
    exact (abs_of_nonneg H0).trans_le H1
  have high (y : ℝ) (hy : T-1≤y) : p y=R y*y⁻¹*y⁻¹ := by
    have H : p y = highDensity U μ y := actual_clamped_high_density_pointwise S M x a b δ y hM hx ha hb hδ hg hv hd
      (by change lo<y; linarith) (by change 16*U<y; linarith)
    rw [H]
    change R y/y^2=R y*y⁻¹*y⁻¹
    rw [div_eq_mul_inv,mul_assoc,←pow_two,inv_pow]
  obtain ⟨C,hC⟩ := (MeasuredFullOptical.actual_measured_weighted_regular S x a b hx ha hb hv hd
      lo (T+1) lo0).2
  let w := weightedSpectralDensity p
  obtain ⟨W,hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hC.continuousOn
  have hn : 0≤W := (norm_nonneg (w lo)).trans (hW lo ⟨le_rfl,by linarith⟩)
  have p0 (y : ℝ) (hy : y≤lo) : p y=0 :=
    actual_clamped_vanishes_through_edge S x a b δ hx ha hb hδ hg hv hd y hy
  have pLow (y : ℝ) (hy : lo≤y) : p y=w y*y⁻¹ := by
    change p y=(y*p y)*y⁻¹
    field_simp [(lo0.trans_le hy).ne']
  have maxCompat (y : ℝ) : p y = p (max lo y) := by
    rcases le_or_gt lo y with H|H
    · rw [max_eq_right H]
    · rw [max_eq_left H.le,p0 y H.le,p0 lo le_rfl]
  let B := max (W*lo⁻¹) (4*D)
  let Cₗ := (C:ℝ)*lo⁻¹+W*(lo^2)⁻¹
  let L := max Cₗ (24*D)
  have L0 : 0≤L := (by positivity : 0≤24*D).trans (le_max_right _ _)
  refine ⟨B,D0.trans ?_,L,L0,?_,?_⟩
  · exact (by nlinarith : D≤4*D).trans (le_max_right _ _)
  · intro y
    rcases le_or_gt y lo with hy|hy
    · rw [p0 y hy,abs_zero]
      exact (by positivity : 0≤4*D).trans (le_max_right _ _)
    rcases le_or_gt y (T+1) with ht|ht
    · rw [pLow y hy.le,abs_mul]
      exact (mul_le_mul (by simpa only [Real.norm_eq_abs] using hW y ⟨hy.le,ht⟩)
        (inverse_norm_on_margin lo0 hy.le) (abs_nonneg _) hn).trans (le_max_left _ _)
    · have h₁ : 1≤y := by linarith
      rw [high y (by linarith),abs_mul,abs_mul]
      have inv := inverse_norm_on_margin (by norm_num : 0<(1:ℝ)) h₁
      simp only [inv_one] at inv
      exact ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) inv).trans
        ((mul_le_of_le_one_right (abs_nonneg _) inv).trans (Rb y))).trans (le_max_right _ _)
  · intro s y hclose
    let s' := max lo s
    let y' := max lo y
    have hS : lo≤s' := le_max_left _ _
    have hY : lo≤y' := le_max_left _ _
    have d : |y'-s'|≤|y-s| := by
      simpa only [s',y',sub_self,abs_zero,max_eq_right (abs_nonneg (y-s))] using abs_max_sub_max_le_max lo y lo s
    have near : |y'-s'|<1 := d.trans_lt hclose
    rw [maxCompat y,maxCompat s]
    change |p y'-p s'|≤L*|y-s|
    refine le_trans ?_ (mul_le_mul_of_nonneg_left d L0)
    rcases le_or_gt T s' with ht|ht
    · have yT : T-1≤y' := by linarith [(abs_lt.mp near).1]
      have s1 : 1≤s' := by linarith
      have y1 : 1≤y' := by linarith
      have H : |R y'-R s'|≤16*D*|y'-s'| := by
        refine (highWeight_moving_slope U0 (by linarith : 16*U<s')
          (near.trans (by linarith : (1:ℝ)<s'/2)) μ).trans ?_
        exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) s1) (abs_nonneg _)
      have I : |y'⁻¹-s'⁻¹|≤|y'-s'| := by
        simpa using inverse_lipschitz_on_margin (by norm_num : 0<(1:ℝ)) y1 s1
      have sInv : |s'⁻¹|≤1 := by simpa using inverse_norm_on_margin (by norm_num : 0<(1:ℝ)) s1
      have yInv : |y'⁻¹|≤1 := by simpa using inverse_norm_on_margin (by norm_num : 0<(1:ℝ)) y1
      have first : |R y'*y'⁻¹-R s'*s'⁻¹|≤20*D*|y'-s'| := by
        refine (abs_product_difference _ _ _ _).trans ?_
        have H1 := (mul_le_of_le_one_right (abs_nonneg (R y'-R s')) yInv).trans H
        have H2 := mul_le_mul (Rb s') I (abs_nonneg _) (by positivity : 0≤4*D)
        linarith
      rw [high y' yT,high s' (by linarith)]
      refine (abs_product_difference _ _ _ _).trans ?_
      have H1 := (mul_le_of_le_one_right (abs_nonneg (R y'*y'⁻¹-R s'*s'⁻¹)) yInv).trans first
      have HB : |R s'*s'⁻¹|≤4*D := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) sInv).trans (Rb s')
      have H2 := mul_le_mul HB I (abs_nonneg _) (by positivity : 0≤4*D)
      exact (show _≤24*D*|y'-s'| by linarith).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    · have sJ : s'∈Icc lo (T+1) := ⟨hS,by linarith⟩
      have yJ : y'∈Icc lo (T+1) := ⟨hY,by linarith [(abs_lt.mp near).2]⟩
      have H : |w y'-w s'|≤(C:ℝ)*|y'-s'| := by simpa only [Real.dist_eq] using hC.dist_le_mul y' yJ s' sJ
      rw [pLow y' hY,pLow s' hS]
      refine (abs_product_difference _ _ _ _).trans ?_
      have H1 := mul_le_mul H (inverse_norm_on_margin lo0 hY) (abs_nonneg _) (by positivity : 0≤(C:ℝ)*|y'-s'|)
      have H2 := mul_le_mul (show |w s'|≤W by simpa only [Real.norm_eq_abs] using hW s' sJ)
        (inverse_lipschitz_on_margin lo0 hY hS) (abs_nonneg _) hn
      refine (add_le_add H1 H2).trans ?_
      exact (show _=Cₗ*|y'-s'| by unfold Cₗ; ring).le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

#print axioms actual_clamped_density_uniform_controls
end SAQG.Release.Section33
