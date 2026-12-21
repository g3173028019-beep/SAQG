import Mathlib.Tactic

/-! Exact three-scale Newton error decomposition with an approximate
right inverse whose defect is quadratic in the actual residual. Norm-loss
parameters and per-grade coefficient bounds remain explicit. The point is
that the previous, data, and outer cutoffs must be strictly separated. -/
noncomputable section
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem pow_one_div_le {T : ℝ} (hT : 1≤T) {a b k : ℕ} (E : a+k≤b) :
    T^a/T^b≤1/T^k := by
  have P := zero_lt_one.trans_le hT
  apply (div_le_div_iff₀ (pow_pos P _) (pow_pos P _)).2
  rw [one_mul,←pow_add]
  exact pow_le_pow_right₀ hT E

private theorem normalized_tail
    (T : ℝ) (H : 1≤T) (c : ℝ) (C : 0≤c) {a b k : ℕ} (E : a+k≤b) :
    (c*T^a)/T^b≤c/T^k := by
  calc
    _ = c*(T^a/T^b) := by ring
    _ ≤ c*(1/T^k) := mul_le_mul_of_nonneg_left (pow_one_div_le H E) C
    _ = _ := by ring

theorem exact_doubly_smoothed_newton_defect
    {E Y : Type*} [AddCommGroup E] [AddCommGroup Y]
    (F : E→Y) (D : E→+Y) (x w dx : E) (y u : Y) :
    y-F (x+dx)=
      (y-F x-u)+D (w-dx)-(D w-u)-(F (x+dx)-F x-D dx) := by
  rw [map_sub]
  abel

/-- The real previous/inner/outer radii are T⁴, T⁵, T⁶. The actual finite
band controls the current iterate's high grades. Here the derivative is
any additive differential, and R need only be a bilinear-residual
approximate right inverse at its current low-ball base point. -/
theorem three_scale_newton_one_step
    {E Y : Type*} [AddCommGroup E] [AddCommGroup Y]
    (p : ℕ→E→ℝ) (q : ℕ→Y→ℝ)
    (pn : ∀ k a,0≤p k a) (qn : ∀ k b,0≤q k b)
    (qa : ∀ k a b,q k (a+b)≤q k a+q k b)
    (qneg : ∀ k a,q k (-a)=q k a)
    (F : E→Y) (D : E→+Y) (x w dx : E) (y u : Y) (T : ℝ) (H : 1≤T)
    (d : ℕ) (K M : ℕ→ℝ) (KD KQ KL : ℝ)
    (Kn : ∀ k,0≤K k) (Mn : ∀ k,0≤M k) (D₀ : 0≤KD) (Q₀ : 0≤KQ) (L₀ : 0≤KL)
    (e₁ : q 0 (y-F x)≤1)
    (hx : ∀ k,p k x≤T^(4*k))
    (highr : ∀ k,q k (y-F x)≤M k*T^(4*(k+d)))
    (gainU : ∀ k,q k u≤(T^5)^k*q 0 (y-F x))
    (tailU : ∀ k m,q k (y-F x-u)≤q (k+m) (y-F x)/(T^5)^m)
    (boundInv : ∀ k,p k w≤K k*(q (k+d) u+p (k+d) x*q d u))
    (gainDX : ∀ k,p k dx≤(T^6)^k*p 0 w)
    (tailDX : ∀ k m,p k (w-dx)≤p (k+m) w/(T^6)^m)
    (first : ∀ h,q 0 (D h)≤KD*p d h)
    (quadratic : q 0 (F (x+dx)-F x-D dx)≤KQ*(p d dx)^2)
    (approx : q 0 (D w-u)≤KL*q d (y-F x)*q d u) :
    let e := q 0 (y-F x)
    p 0 dx≤(2*K 0)*T^(10*d)*e ∧
    ∀ b : ℕ,
      let m := b+15*d
      q 0 (y-F (x+dx))≤(4*KQ*(K 0)^2+KL)*T^(32*d)*e^2+
        (M m+KD*(2*K (d+m))+KL*M (d+m))/T^b := by
  intro e
  have e₀ : 0≤e := qn _ _
  have T₀ : 0<T := zero_lt_one.trans_le H
  have U (k : ℕ) : q k u≤T^(5*k)*e := by
    simpa only [pow_mul] using gainU k
  have W (k : ℕ) : p k w≤(2*K k)*T^(5*(k+2*d))*e := by
    have T₁ : T^(5*(k+d))≤T^(5*(k+2*d)) := pow_le_pow_right₀ H (by omega)
    have T₂ : T^(4*(k+d)+5*d)≤T^(5*(k+2*d)) := pow_le_pow_right₀ H (by omega)
    calc
      _ ≤ K k*(q (k+d) u+p (k+d) x*q d u) := boundInv k
      _ ≤ K k*(T^(5*(k+d))*e+T^(4*(k+d))*(T^(5*d)*e)) :=
        mul_le_mul_of_nonneg_left (add_le_add (U (k+d))
          (mul_le_mul (hx (k+d)) (U d) (qn _ _) (by positivity))) (Kn k)
      _ = K k*(T^(5*(k+d))*e+T^(4*(k+d)+5*d)*e) := by rw [pow_add,mul_assoc]
      _ ≤ K k*(T^(5*(k+2*d))*e+T^(5*(k+2*d))*e) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right T₁ e₀)
          (mul_le_mul_of_nonneg_right T₂ e₀)) (Kn k)
      _ = _ := by ring
  have W₀ : p 0 w≤(2*K 0)*T^(10*d)*e := by
    have J := W 0
    rw [show 5*(0+2*d)=10*d by omega] at J
    exact J
  have DX (k : ℕ) : p k dx≤(2*K 0)*T^(6*k+10*d)*e := by
    calc
      _ ≤ (T^6)^k*p 0 w := gainDX k
      _ ≤ (T^6)^k*((2*K 0)*T^(10*d)*e) :=
        mul_le_mul_of_nonneg_left W₀ (by positivity)
      _ = _ := by rw [←pow_mul,pow_add]; ring
  refine ⟨by simpa only [Nat.mul_zero,Nat.zero_add] using DX 0,?_⟩
  intro b
  let m := b+15*d
  let c₁ := M m
  let c₂ := KD*(2*K (d+m))
  let c₃ := KL*M (d+m)
  have C₁ : 0≤c₁ := Mn m
  have C₂ : 0≤c₂ := mul_nonneg D₀ (mul_nonneg zero_le_two (Kn _))
  have C₃ : 0≤c₃ := mul_nonneg L₀ (Mn _)
  have tail : q 0 (y-F x-u)≤c₁/T^b := by
    calc
      _ ≤ q (0+m) (y-F x)/(T^5)^m := tailU 0 m
      _ ≤ (M m*T^(4*(m+d)))/T^(5*m) := by
        simp only [←pow_mul,Nat.zero_add]
        exact div_le_div_of_nonneg_right (highr m) (pow_nonneg T₀.le (5*m))
      _ ≤ _ := normalized_tail T H _ C₁ (by unfold m; omega)
  have Dtail : q 0 (D (w-dx))≤c₂/T^b := by
    calc
      _ ≤ KD*p d (w-dx) := first _
      _ ≤ KD*(p (d+m) w/(T^6)^m) := mul_le_mul_of_nonneg_left (tailDX _ _) D₀
      _ ≤ KD*(((2*K (d+m))*T^(5*(d+m+2*d))*e)/T^(6*m)) := by
        simp only [←pow_mul]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (W (d+m)) (pow_nonneg T₀.le (6*m))) D₀
      _ ≤ KD*(((2*K (d+m))*T^(5*(d+m+2*d)))/T^(6*m)) := by
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (mul_nonneg (mul_nonneg zero_le_two (Kn _))
            (pow_nonneg T₀.le _)) e₁) (pow_nonneg T₀.le _)) D₀
      _ = c₂*T^(5*(d+m+2*d))/T^(6*m) := by unfold c₂; ring
      _ ≤ _ := normalized_tail T H c₂ C₂ (by unfold m; omega)
  have Qerr : q 0 (F (x+dx)-F x-D dx)≤
      (4*KQ*(K 0)^2)*T^(32*d)*e^2 := by
    calc
      _ ≤ KQ*(p d dx)^2 := quadratic
      _ ≤ KQ*((2*K 0)*T^(6*d+10*d)*e)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pn _ _) (DX d) 2) Q₀
      _ = _ := by
        rw [mul_pow,mul_pow,←pow_mul,show (6*d+10*d)*2=32*d by omega]
        ring
  have qR : q d (y-F x)≤T^(5*d)*e + M (d+m)*T^(8*d)/T^m := by
    have Eq : y-F x=u+(y-F x-u) := by abel
    calc
      q d (y-F x) = q d (u+(y-F x-u)) := congrArg (q d) Eq
      _ ≤ q d u+q d (y-F x-u) := qa _ _ _
      _ ≤ T^(5*d)*e+q (d+m) (y-F x)/(T^5)^m := add_le_add (U d) (tailU d m)
      _ ≤ T^(5*d)*e+(M (d+m)*T^(4*(d+m+d)))/T^(5*m) := by
        simp only [←pow_mul]
        exact add_le_add (le_refl _) (div_le_div_of_nonneg_right (highr (d+m)) (pow_nonneg T₀.le (5*m)))
      _ = _ := by
        rw [show 4*(d+m+d)=8*d+4*m by omega,show 5*m=4*m+m by omega,pow_add,pow_add]
        field_simp [T₀.ne']
  have Lerr : q 0 (D w-u)≤KL*T^(32*d)*e^2+c₃/T^b := by
    have T₁ : T^(10*d)≤T^(32*d) := pow_le_pow_right₀ H (by omega)
    calc
      _ ≤ KL*q d (y-F x)*q d u := approx
      _ ≤ KL*(T^(5*d)*e+M (d+m)*T^(8*d)/T^m)*(T^(5*d)*e) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left qR L₀) (U d) (qn _ _)
          (mul_nonneg L₀ (add_nonneg (mul_nonneg (pow_nonneg T₀.le _) e₀)
            (div_nonneg (mul_nonneg (Mn _) (pow_nonneg T₀.le _)) (pow_nonneg T₀.le _))))
      _ = KL*T^(10*d)*e^2+((c₃*T^(13*d))/T^m)*e := by
        unfold c₃
        rw [show 10*d=5*d+5*d by omega,show 13*d=8*d+5*d by omega,pow_add,pow_add]
        ring
      _ ≤ KL*T^(32*d)*e^2+c₃/T^b := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left T₁ L₀) (sq_nonneg _)
        · exact (mul_le_of_le_one_right (div_nonneg (mul_nonneg C₃ (pow_nonneg T₀.le _))
            (pow_nonneg T₀.le _)) e₁).trans
            (normalized_tail T H c₃ C₃ (by unfold m; omega))
  have qs (k : ℕ) (a b : Y) : q k (a-b)≤q k a+q k b := by
    simpa only [sub_eq_add_neg,qneg] using qa k a (-b)
  have QE : q 0 (y-F (x+dx))≤q 0 (y-F x-u)+q 0 (D (w-dx))+
      q 0 (D w-u)+q 0 (F (x+dx)-F x-D dx) := by
    rw [exact_doubly_smoothed_newton_defect F D x w dx y u]
    apply (qs _ _ _).trans
    apply add_le_add _ le_rfl
    apply (qs _ _ _).trans
    exact add_le_add (qa _ _ _) le_rfl
  apply QE.trans
  have C := add_le_add (add_le_add (add_le_add tail Dtail) Lerr) Qerr
  have Remainder : c₁/T^b+c₂/T^b+(KL*T^(32*d)*e^2+c₃/T^b)+
       (4*KQ*(K 0)^2)*T^(32*d)*e^2 =
       (4*KQ*(K 0)^2+KL)*T^(32*d)*e^2+(c₁+c₂+c₃)/T^b := by ring
  exact C.trans_eq Remainder

#print axioms exact_doubly_smoothed_newton_defect
#print axioms three_scale_newton_one_step
end SAQG.Sections.Gravity.MaterialNash
