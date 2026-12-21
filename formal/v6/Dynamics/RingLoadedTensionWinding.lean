import Dynamics.RingUniformHolonomyGround
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! §23 lines 6928–6929, separate longitudinal pressure rather than
the null contraction. A large *winding index* supplies a nonzero
tension image at every circumference on the physical loaded gap
measure. No large axial-harmonic limit is used. -/
namespace SAQG.Full.Dynamics
open Set MeasureTheory SAQG.Quantum
noncomputable section
set_option maxHeartbeats 1200000

def actualTensionWinding (P : PositiveRingHeat) (w : ℤ) (l : ℝ) : ℝ :=
  ringImage P w l-ringPressureImage P w l

private theorem loaded_axialHeat_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SpectralPort ι) (x a b δ u v : ℝ)
    (hu : 0≤u) (huv : u≤v) (hg : ∀ i,δ≤S.mass i^2) :
    axialHeat S x a b v ≤ axialHeat S x a b u * Real.exp (-δ*(v-u)) := by
  unfold axialHeat
  rw [←integral_mul_const]
  refine integral_mono_ae (axialHeat_integrable_atom S x a b δ v (hu.trans huv) hg)
    ((axialHeat_integrable_atom S x a b δ u hu hg).mul_const _) ?_
  filter_upwards [axialGapMeasure_gap S x a b δ hg] with y hy
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hy)]

private theorem normalizedImage_integral (P : PositiveRingHeat) (w : ℤ) (l c : ℝ) (hl : 0<l) :
    Real.exp (c*l)*ringImage P w l/l=
      ∫ t, P.H (l*t)*Real.exp ((c-(w:ℝ)^2/(4*t))*l) ∂ringTime := by
  have hscale : ringImage P w l = l*∫ t, ringImageBody P w l (l*t) ∂ringTime := by
    simpa only [ringImage,ringTime,smul_eq_mul,mul_zero] using
      (integral_comp_mul_left_Ioi' (ringImageBody P w l) 0 hl).symm
  rw [hscale, show Real.exp (c*l)*(l*∫ t,ringImageBody P w l (l*t) ∂ringTime)/l=
      Real.exp (c*l)*(∫ t,ringImageBody P w l (l*t) ∂ringTime) by field_simp,
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ringTime_ae] with t ht
  have he : ringRadius w l (l*t)=(w:ℝ)^2/(4*t)*l := by
    unfold ringRadius
    field_simp [hl.ne',ht.ne']
  unfold ringImageBody
  rw [he,mul_left_comm,←Real.exp_add]
  congr 2
  ring

private theorem normalizedImage_integrable (P : PositiveRingHeat) (w : ℤ) (l c : ℝ) (hl : 0<l) :
    Integrable (fun t => P.H (l*t)*Real.exp ((c-(w:ℝ)^2/(4*t))*l)) ringTime := by
  have hs : Integrable (fun t => ringImageBody P w l (l*t)) ringTime := by
    have H := (integrableOn_Ioi_comp_mul_left_iff (ringImageBody P w l) 0 hl).2
    exact H (by simpa only [mul_zero,ringTime,IntegrableOn] using ringImageBody_integrable P w l hl)
  refine (hs.const_mul (Real.exp (c*l))).congr ?_
  filter_upwards [ringTime_ae] with t ht
  change Real.exp (c*l)*ringImageBody P w l (l*t)=_
  have he : ringRadius w l (l*t)=(w:ℝ)^2/(4*t)*l := by
    unfold ringRadius
    field_simp [hl.ne',ht.ne']
  unfold ringImageBody
  rw [he,mul_left_comm,←Real.exp_add]
  congr 2
  ring


private theorem normalizedImage_antitone (P : PositiveRingHeat) (w : ℤ)
    (hShift : ∀ u v, 0<u → u≤v → P.H v ≤ P.H u*Real.exp (-P.gap*(v-u))) :
    AntitoneOn (fun l => Real.exp ((abs (w:ℝ) *Real.sqrt P.gap)*l)*ringImage P w l/l)
      (Ioi (0:ℝ)) := by
  let c := abs (w:ℝ) *Real.sqrt P.gap
  intro u hu v hv huv
  change 0<u at hu
  change 0<v at hv
  change Real.exp (c*v)*ringImage P w v/v ≤ Real.exp (c*u)*ringImage P w u/u
  rw [normalizedImage_integral P w u c hu,normalizedImage_integral P w v c hv]
  refine integral_mono_ae (normalizedImage_integrable P w v c hv)
    (normalizedImage_integrable P w u c hu) ?_
  filter_upwards [ringTime_ae] with t ht
  let C := (w:ℝ)^2/(4*t)
  have hm : c≤P.gap*t+C := by
    have hW : abs (w:ℝ)^2=(w:ℝ)^2 := sq_abs _
    have hs := Real.sq_sqrt P.gap_pos.le
    have he : P.gap*t+C-c=(2*Real.sqrt P.gap*t-abs (w:ℝ))^2/(4*t) := by
      unfold C c
      field_simp [ht.ne']
      nlinarith only [hW, congrArg (fun y : ℝ => 4*t^2*y) hs]
    linarith [div_nonneg (sq_nonneg (2*Real.sqrt P.gap*t-abs (w:ℝ))) (show 0≤4*t by positivity)]
  change P.H (v*t)*Real.exp ((c-C)*v) ≤ P.H (u*t)*Real.exp ((c-C)*u)
  calc
    _ ≤ (P.H (u*t)*Real.exp (-P.gap*(v*t-u*t)))*Real.exp ((c-C)*v) :=
      mul_le_mul_of_nonneg_right (hShift _ _ (mul_pos hu ht) (mul_le_mul_of_nonneg_right huv ht.le)) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc,←Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (P.bounds _ (mul_pos hu ht)).1.le
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hm)]

theorem actual_tension_winding_negative_of_loaded_gap (P : PositiveRingHeat) (w : ℤ) (l : ℝ)
    (hl : 0<l) (hWind : 2 < abs (w:ℝ) *Real.sqrt P.gap*l)
    (hShift : ∀ u v, 0<u → u≤v → P.H v ≤ P.H u*Real.exp (-P.gap*(v-u))) :
    actualTensionWinding P w l<0 := by
  let c := abs (w:ℝ) *Real.sqrt P.gap
  let e := Real.exp (c*l)
  let I := ringImage P w l
  let R := ringRate P w l
  have hE : HasDerivAt (fun L => Real.exp (c*L)) (e*c) l := by
    simpa only [e,id_eq,mul_one] using ((hasDerivAt_id l).const_mul c).exp
  have hM : HasDerivAt (fun L => Real.exp (c*L)*ringImage P w L) (e*c*I+e*R) l :=
    hE.mul (ringImage_hasDeriv P w l hl)
  have hQ : HasDerivAt (fun L => Real.exp (c*L)*ringImage P w L/L)
      (((e*c*I+e*R)*l-e*I)/l^2) l := by
    simpa only [mul_one] using hM.fun_div (hasDerivAt_id' l) hl.ne'
  have hd := (normalizedImage_antitone P w hShift).derivWithin_nonpos (x:=l)
  change derivWithin (fun L => Real.exp (c*L)*ringImage P w L/L) (Ioi (0:ℝ)) l≤0 at hd
  have hlSet : l∈Ioi (0:ℝ) := hl
  rw [hQ.hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffWithinAt hlSet)] at hd
  have hAlg : (e*c*I+e*R)*l-e*I=e*(actualTensionWinding P w l+(c*l-2)*I) := by
    unfold I R actualTensionWinding
    rw [ringPressureImage_eq_rate P w l hl]
    ring
  rw [hAlg] at hd
  rw [div_eq_mul_inv] at hd
  have hN := nonpos_of_mul_nonpos_left hd (inv_pos.mpr (sq_pos_of_pos hl))
  have hN' : actualTensionWinding P w l+(c*l-2)*I≤0 :=
    nonpos_of_mul_nonpos_right hN (Real.exp_pos _)
  have hPos : 0<(c*l-2)*I := mul_pos (sub_pos.mpr hWind) (ringImage_pos P w l hl)
  linarith

theorem actual_loaded_has_strict_tension_winding
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SpectralPort ι)
    (x a b δ l : ℝ) (ha : 0<a) (hb : 0<b) (hδ : 0<δ) (hg : ∀ i,δ≤S.mass i^2)
    (hl : 0<l) :
    ∃ n : ℕ, 0<n ∧
      actualTensionWinding (loadedAxialHeat S x a b δ ha hb hδ hg) (n:ℤ) l<0 := by
  have ht := mul_pos (Real.sqrt_pos.mpr hδ) hl
  obtain ⟨n, hn⟩ := exists_nat_gt (2/(Real.sqrt δ*l))
  have hn' : 2<(n:ℝ)*(Real.sqrt δ*l) := (div_lt_iff₀ ht).mp hn
  have hnPos : 0<n := by
    by_contra! h
    absurd hn'
    simp [Nat.eq_zero_of_le_zero h]
  refine ⟨n,hnPos,actual_tension_winding_negative_of_loaded_gap _ _ l hl ?_ ?_⟩
  · change 2 < abs ((n:ℤ):ℝ) * Real.sqrt δ * l
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg n),mul_assoc]
    exact hn'
  · intro u v hu huv
    exact loaded_axialHeat_shift S x a b δ u v hu.le huv hg

#print axioms actual_tension_winding_negative_of_loaded_gap
#print axioms actual_loaded_has_strict_tension_winding
end
end SAQG.Full.Dynamics
