import Release.ConformalScalarKG
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Mass- and momentum-uniform scalar energy for the genuine de Sitter
conjugated mode on each compact conformal slab. The bound does not
assume finiteness of any positive moment of the mass spectral measure.
Existence of all the initial-value solutions is a distinct question. -/
namespace SAQG.Release.ConformalScalarKG
open Set
noncomputable section
set_option maxHeartbeats 1300000

def slabEnergy (p massSq a u v : ℝ) : ℝ :=
  (v^2+(p^2+1+massSq*a^2)*u^2)/2

theorem energy_control (p massSq A a u v : ℝ) (hm : 0≤massSq) (ha : 0≤a) (hA : a≤A) :
    (1+2*a^2)*u*v+massSq*a^3*u^2 ≤ (1+2*A^2+2*A)*slabEnergy p massSq a u v := by
  let E := slabEnergy p massSq a u v
  have hM : 0 ≤ massSq*a^2*u^2 := by positivity
  have hP : 0 ≤ p^2*u^2 := by positivity
  have e0 : 0 ≤ E := by dsimp [E,slabEnergy]; positivity
  have huv : u*v ≤ E := by
    dsimp [E,slabEnergy]
    nlinarith [sq_nonneg (u-v)]
  have hmass : massSq*a^2*u^2≤2*E := by
    dsimp [E,slabEnergy]
    nlinarith [sq_nonneg u,sq_nonneg v]
  have haSq : a^2≤A^2 := pow_le_pow_left₀ ha hA 2
  have h1 : (1+2*a^2)*u*v ≤ (1+2*A^2)*E := calc
    _ = (1+2*a^2)*(u*v) := by ring
    _ ≤ (1+2*a^2)*E := mul_le_mul_of_nonneg_left huv (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) e0
  have h2 : massSq*a^3*u^2 ≤ 2*A*E := calc
    _ = a*(massSq*a^2*u^2) := by ring
    _ ≤ A*(massSq*a^2*u^2) := mul_le_mul_of_nonneg_right hA hM
    _ ≤ A*(2*E) := mul_le_mul_of_nonneg_left hmass (ha.trans hA)
    _ = _ := by ring
  change _ ≤ (1+2*A^2+2*A)*E
  linarith

theorem slab_uniform_impulse (p massSq T : ℝ) (hm : 0≤massSq) (hT : 0≤T) (hT₁ : T<1)
    (u v : ℝ→ℝ) (h0 : u 0=0) (h1 : v 0=1)
    (hu : ∀ t∈Icc 0 T, HasDerivAt u (v t) t)
    (hv : ∀ t∈Icc 0 T, HasDerivAt v (-(p^2+(massSq-2)*(deSitterScale t)^2)*u t) t) :
    ∀ t∈Icc 0 T, (u t/deSitterScale t)^2 ≤
      Real.exp ((1+2*(deSitterScale T)^2+2*deSitterScale T)*t) := by
  let a := deSitterScale
  let E := fun t => slabEnergy p massSq (a t) (u t) (v t)
  let dE := fun t => (1+2*(a t)^2)*u t*v t + massSq*(a t)^3*(u t)^2
  let C := 1+2*(a T)^2+2*a T
  have ha (t : ℝ) (ht : t∈Icc 0 T) : 0<a t := deSitterScale_pos (ht.2.trans_lt hT₁)
  have haB (t : ℝ) (ht : t∈Icc 0 T) : a t≤a T :=
    (inv_le_inv₀ (sub_pos.mpr (ht.2.trans_lt hT₁)) (sub_pos.mpr hT₁)).2
      (sub_le_sub_left ht.2 _)
  have hder (t : ℝ) (ht : t∈Icc 0 T) : HasDerivAt E (dE t) t := by
    have hA := scale_first (ht.2.trans_lt hT₁)
    have hp := (hasDerivAt_const t (p^2+1)).add ((hA.pow 2).const_mul massSq)
    have H := (((hv t ht).pow 2).add (hp.mul ((hu t ht).pow 2))).div_const 2
    change HasDerivAt E _ t at H
    convert H using 1
    simp only [dE,a,Pi.pow_apply,Pi.add_apply,zero_add]
    ring
  have hD (t : ℝ) (ht : t∈Icc 0 T) : dE t≤C*E t :=
    energy_control p massSq (a T) (a t) (u t) (v t) hm (ha t ht).le (haB t ht)
  let w := fun t => Real.exp (-C*t)*E t
  let dw := fun t => Real.exp (-C*t)*(dE t-C*E t)
  have hW (t : ℝ) (ht : t∈Icc 0 T) : HasDerivAt w (dw t) t := by
    have H := ((((hasDerivAt_id t).const_mul (-C)).exp).mul (hder t ht))
    change HasDerivAt w _ t at H
    convert H using 1
    simp only [dw,id_eq,mul_one]
    ring
  have hc : ContinuousOn w (Icc (0:ℝ) T) := fun t ht =>
    (hW t ht).continuousAt.continuousWithinAt
  have anti : AntitoneOn w (Icc (0:ℝ) T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc
      (fun t ht => (hW t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hD t (interior_subset ht))))
  intro t ht
  have he0 : w 0=1/2 := by simp [w,E,slabEnergy,h0,h1]
  have hwt : w t≤1/2 := (anti ⟨le_rfl,hT⟩ ht ht.1).trans_eq he0
  have hb : E t≤(1/2)*Real.exp (C*t) := by
    have hh := mul_le_mul_of_nonneg_left hwt (Real.exp_pos (C*t)).le
    have he : Real.exp (C*t) * w t=E t := by
      dsimp [w]
      rw [← mul_assoc,← Real.exp_add]
      simp
    rw [he,mul_comm] at hh
    exact hh
  have huv : (u t)^2≤2*E t := by
    dsimp [E,slabEnergy]
    nlinarith [mul_nonneg (sq_nonneg p) (sq_nonneg (u t)),
      mul_nonneg (mul_nonneg hm (sq_nonneg (a t))) (sq_nonneg (u t)),sq_nonneg (v t)]
  have h1a : 1 ≤ a t := by
    change 1≤(1-t)⁻¹
    rw [← one_div,le_div_iff₀ (sub_pos.mpr (ht.2.trans_lt hT₁)),one_mul]
    linarith [ht.1]
  calc
    _ ≤ (u t)^2 := by
      rw [div_pow,div_le_iff₀ (pow_pos (ha t ht) 2)]
      exact le_mul_of_one_le_right (sq_nonneg (u t)) (by nlinarith)
    _ ≤ 2*E t := huv
    _ ≤ _ := by linarith

#print axioms energy_control
#print axioms slab_uniform_impulse
end
end SAQG.Release.ConformalScalarKG
