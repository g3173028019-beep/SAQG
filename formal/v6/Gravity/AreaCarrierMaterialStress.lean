import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Original §26 lines 7294–7331, 7354–7370 and 7389–7408.
This is the unrestricted metric variation of the physical determinant
plus an internal two-form term. The transported spatial label Jacobian
and a proper screen count enter only after that variation. -/
open Matrix
open scoped Matrix
noncomputable section
namespace SAQG.Gravity.AreaCarrier
set_option maxHeartbeats 1550000

abbrev CarrierVec (n : ℕ) := Fin n→ℝ
abbrev CarrierMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def metricPair {n : ℕ} (g : CarrierMat n) (a b : CarrierVec n) : ℝ :=
  ∑ i,∑ j,a i*g i j*b j

def liftedMetricPair {n q : ℕ} (g : CarrierMat n) (h : CarrierMat q)
    (a b : CarrierVec n) (C D : CarrierVec q) : ℝ :=
  metricPair g a b+metricPair h C D

private theorem metricPair_add_smul_left {n : ℕ} (g : CarrierMat n)
    (a b c : CarrierVec n) (t : ℝ) :
    metricPair g (a+t • b) c=metricPair g a c+t*metricPair g b c := by
  unfold metricPair
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

private theorem metricPair_add_smul_right {n : ℕ} (g : CarrierMat n)
    (a b c : CarrierVec n) (t : ℝ) :
    metricPair g a (b+t • c)=metricPair g a b+t*metricPair g a c := by
  unfold metricPair
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

private theorem metricPair_affine_metric {n : ℕ} (g J : CarrierMat n)
    (a b : CarrierVec n) (t : ℝ) :
    metricPair (g+t • J) a b=metricPair g a b+t*metricPair J a b := by
  unfold metricPair
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

private theorem metricPair_symmetric {n : ℕ} (g : CarrierMat n) (hg : gᵀ=g)
    (a b : CarrierVec n) : metricPair g a b=metricPair g b a := by
  unfold metricPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : g j i=g i j := congrArg (fun H : CarrierMat n => H i j) hg
  rw [he]
  ring

theorem carrier_lifted_null_front_geometry {n q : ℕ} (g : CarrierMat n) (h : CarrierMat q)
    (hg : gᵀ=g) (hh : hᵀ=h) (V E : CarrierVec n) (C D : CarrierVec q)
    (hE : 0<liftedMetricPair g h E E D D)
    (hC : 0≤metricPair h C C) (hp : 0≤metricPair h (C+D) (C+D))
    (hm : 0≤metricPair h (C-D) (C-D))
    (nplus : liftedMetricPair g h (V+E) (V+E) (C+D) (C+D)=0)
    (nminus : liftedMetricPair g h (V-E) (V-E) (C-D) (C-D)=0) :
    let Λ := liftedMetricPair g h E E D D
    0<Λ ∧ liftedMetricPair g h V E C D=0 ∧ liftedMetricPair g h V V C C= -Λ ∧
      metricPair g (V+E) (V+E)= -metricPair h (C+D) (C+D) ∧
      metricPair g (V-E) (V-E)= -metricPair h (C-D) (C-D) ∧
      metricPair g (V+E) (V+E)≤0 ∧ metricPair g (V-E) (V-E)≤0 ∧
      metricPair g V V<0 := by
  intro Λ
  unfold liftedMetricPair at nplus nminus
  have hP : metricPair g (V+E) (V+E)= -metricPair h (C+D) (C+D) := by linarith
  have hM : metricPair g (V-E) (V-E)= -metricPair h (C-D) (C-D) := by linarith
  have expand (w : ℝ) :
      liftedMetricPair g h (V+w • E) (V+w • E) (C+w • D) (C+w • D)=
        liftedMetricPair g h V V C C+2*w*liftedMetricPair g h V E C D+w^2*Λ := by
    simp only [liftedMetricPair,metricPair_add_smul_left,metricPair_add_smul_right,
      metricPair_symmetric g hg E V,metricPair_symmetric h hh D C,Λ]
    ring
  have pp : liftedMetricPair g h V V C C+2*liftedMetricPair g h V E C D+Λ=0 := by
    simpa [liftedMetricPair,one_smul] using (expand 1).symm.trans
      (by simpa [liftedMetricPair,one_smul] using nplus)
  have mm : liftedMetricPair g h V V C C-2*liftedMetricPair g h V E C D+Λ=0 := by
    have he : liftedMetricPair g h (V+(-1:ℝ) • E) (V+(-1:ℝ) • E)
        (C+(-1:ℝ) • D) (C+(-1:ℝ) • D)=0 := by
      simpa only [liftedMetricPair,neg_one_smul,sub_eq_add_neg] using nminus
    have hb := (expand (-1)).symm.trans he
    linarith only [hb]
  have hG : liftedMetricPair g h V V C C= -Λ := by linarith only [pp,mm]
  refine ⟨hE,by linarith only [pp,mm],hG,hP,hM,by linarith,by linarith,?_⟩
  unfold liftedMetricPair at hG
  linarith only [hG,hC,hE]

def carrierPullbackGram {n q : ℕ} (g : CarrierMat n) (h : CarrierMat q)
    (V E : CarrierVec n) (C D : CarrierVec q) (lam : ℝ) : CarrierMat 2 :=
  let tt := liftedMetricPair g h V V C C
  let ts := liftedMetricPair g h V E C D
  let ss := liftedMetricPair g h E E D D
  !![tt,lam*ts; lam*ts,lam^2*ss]

def literalCarrierActionDensity {n q : ℕ} (T : ℝ) (g : CarrierMat n) (h B : CarrierMat q)
    (V E : CarrierVec n) (C D : CarrierVec q) (lam : ℝ) : ℝ :=
  (-T)*Real.sqrt (-(carrierPullbackGram g h V E C D lam).det)+
    T*lam*metricPair B C D

theorem carrier_advected_gram {n q : ℕ} (g : CarrierMat n) (h : CarrierMat q)
    (V E : CarrierVec n) (C D : CarrierVec q) (lam Λ : ℝ)
    (hV : liftedMetricPair g h V V C C= -Λ)
    (hVE : liftedMetricPair g h V E C D=0)
    (hE : liftedMetricPair g h E E D D=Λ) :
    carrierPullbackGram g h V E C D lam=!![-Λ,0;0,Λ*lam^2] := by
  simp only [carrierPullbackGram,hV,hVE,hE,mul_zero]
  rw [mul_comm (lam^2) Λ]

theorem literal_carrier_full_metric_variation {n q : ℕ} (T lam Λ : ℝ)
    (hl : 0<lam) (hΛ : 0<Λ) (g J : CarrierMat n) (h B : CarrierMat q)
    (V E : CarrierVec n) (C D : CarrierVec q)
    (hV : liftedMetricPair g h V V C C= -Λ)
    (hVE : liftedMetricPair g h V E C D=0)
    (hE : liftedMetricPair g h E E D D=Λ) :
    HasDerivAt (fun t : ℝ => literalCarrierActionDensity T (g+t • J) h B V E C D lam)
      (T*lam/2*(metricPair J V V-metricPair J E E)) 0 := by
  let a := metricPair J V V
  let b := metricPair J V E
  let c := metricPair J E E
  let rad := fun t : ℝ => -((-Λ+t*a)*(lam^2*(Λ+t*c))-(lam*(t*b))^2)
  have he (t : ℝ) : -(carrierPullbackGram (g+t • J) h V E C D lam).det=rad t := by
    unfold carrierPullbackGram
    rw [Matrix.det_fin_two_of]
    have hL (A B' : CarrierVec n) (P Q : CarrierVec q) :
        liftedMetricPair (g+t • J) h A B' P Q=
          liftedMetricPair g h A B' P Q+t*metricPair J A B' := by
      unfold liftedMetricPair
      rw [metricPair_affine_metric]
      ring
    rw [hL,hL,hL,hV,hVE,hE,zero_add]
    unfold rad a b c
    ring
  have hrad0 : rad 0=(Λ*lam)^2 := by unfold rad; ring
  have hsq : Real.sqrt (rad 0)=Λ*lam := by
    rw [hrad0,Real.sqrt_sq (mul_pos hΛ hl).le]
  have hA : HasDerivAt (fun t : ℝ => -Λ+t*a) a 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const a).const_add (-Λ)
  have hC : HasDerivAt (fun t : ℝ => lam^2*(Λ+t*c)) (lam^2*c) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const c).const_add Λ).const_mul (lam^2)
  have hB : HasDerivAt (fun t : ℝ => lam*(t*b)) (lam*b) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_mul lam
  have hd : HasDerivAt rad (Λ*lam^2*(c-a)) 0 := by
    have H := HasDerivAt.neg (HasDerivAt.fun_sub (hA.fun_mul hC) (hB.fun_pow 2))
    simp only [zero_mul,add_zero,mul_zero,show (2:ℕ)-1=1 by decide,pow_one,sub_zero] at H
    convert H using 1
    ring
  have hp : rad 0≠0 := by rw [hrad0]; positivity
  have hs := (Real.hasDerivAt_sqrt hp).comp 0 hd
  have H := (hs.const_mul (-T)).add_const (T*lam*metricPair B C D)
  have hval : (-T)*((1/(2*Real.sqrt (rad 0)))*(Λ*lam^2*(c-a)))=T*lam/2*(a-c) := by
    rw [hsq]
    field_simp [hΛ.ne',hl.ne']
    ring
  have hfun : (fun t : ℝ => literalCarrierActionDensity T (g+t • J) h B V E C D lam)=
      (fun t : ℝ => (-T)*Real.sqrt (rad t)+T*lam*metricPair B C D) := by
    funext t
    simp only [literalCarrierActionDensity,he]
  rw [hfun]
  rw [hval] at H
  exact H

theorem intrinsic_sheet_density_determinant_invariant (Γ : CarrierMat 2) (T : ℝ)
    (hD : Γ.det<0) :
    Matrix.det ((-T*Real.sqrt (-Γ.det)) • Γ⁻¹)= -T^2 := by
  have hn : Γ.det≠0 := hD.ne
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv,
    mul_pow,Real.sq_sqrt (neg_pos.mpr hD).le,Ring.inverse_eq_inv]
  field_simp [hn]

def carrierSpatialJacobian (J : CarrierMat 3) : ℝ := J.det
def carrierScreenJacobian (J : CarrierMat 3) : ℝ :=
  J 1 1*J 2 2-J 1 2*J 2 1
def actualCarrierDensitizedEnergy (T n₀ lam detJ : ℝ) : ℝ := T*n₀*lam/detJ
def actualScreenCrossingCount (n₀ Dscreen : ℝ) : ℝ := n₀/Dscreen

theorem actual_spatial_screen_flux_density (J : CarrierMat 3) (T n₀ lam c : ℝ)
    (h0 : J 0 0=lam*c) (h1 : J 1 0=0) (h2 : J 2 0=0)
    (hl : 0<lam) (hc : 0<c) (hD : 0<carrierSpatialJacobian J) :
    0<carrierScreenJacobian J ∧
    actualCarrierDensitizedEnergy T n₀ lam (carrierSpatialJacobian J)*c=
      T*actualScreenCrossingCount n₀ (carrierScreenJacobian J) := by
  have hJ : carrierSpatialJacobian J=lam*c*carrierScreenJacobian J := by
    unfold carrierSpatialJacobian carrierScreenJacobian
    rw [Matrix.det_fin_three,h0,h1,h2]
    ring
  have hd : 0<carrierScreenJacobian J := by
    have h := hJ ▸ hD
    exact pos_of_mul_pos_right h (mul_nonneg hl.le hc.le)
  refine ⟨hd,?_⟩
  rw [actualCarrierDensitizedEnergy,actualScreenCrossingCount,hJ]
  field_simp [hl.ne',hc.ne',hd.ne']

def actualCarrierDensitizedStress (r : ℝ) (V E : CarrierVec 4) : CarrierMat 4 :=
  fun i j => r*(V i*V j-E i*E j)

theorem original_carrier_metric_variation_density (T n₀ lam Λ detJ : ℝ)
    (hl : 0<lam) (hΛ : 0<Λ) (_hJ : detJ≠0) (g J : CarrierMat 4)
    {q : ℕ} (h B : CarrierMat q) (V E : CarrierVec 4) (C D : CarrierVec q)
    (hV : liftedMetricPair g h V V C C= -Λ)
    (hVE : liftedMetricPair g h V E C D=0) (hE : liftedMetricPair g h E E D D=Λ)
    (hVt : V 0=1) (hEt : E 0=0) :
    let r := actualCarrierDensitizedEnergy T n₀ lam detJ
    let W := actualCarrierDensitizedStress r V E
    W 0 0=r ∧ HasDerivAt
      (fun t : ℝ => n₀*literalCarrierActionDensity T (g+t • J) h B V E C D lam/detJ)
      ((∑ i,∑ j,W i j*J i j)/2) 0 := by
  intro r W
  refine ⟨by simp [W,actualCarrierDensitizedStress,hVt,hEt],?_⟩
  have hd := ((literal_carrier_full_metric_variation T lam Λ hl hΛ g J h B V E C D hV hVE hE).const_mul n₀).div_const detJ
  have hsum : (∑ i,∑ j,W i j*J i j)=r*(metricPair J V V-metricPair J E E) := by
    unfold W actualCarrierDensitizedStress metricPair
    rw [mul_sub,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have he : n₀*(T*lam/2*(metricPair J V V-metricPair J E E))/detJ=(∑ i,∑ j,W i j*J i j)/2 := by
    rw [hsum]
    unfold r actualCarrierDensitizedEnergy
    ring
  rw [←he]
  exact hd

#print axioms carrier_lifted_null_front_geometry
#print axioms carrier_advected_gram
#print axioms literal_carrier_full_metric_variation
#print axioms intrinsic_sheet_density_determinant_invariant
#print axioms actual_spatial_screen_flux_density
#print axioms original_carrier_metric_variation_density
end SAQG.Gravity.AreaCarrier
