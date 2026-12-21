import Dynamics.RingDirect

/-! Exact antiperiodic direct energy from true odd/even partitions
of absolutely convergent periodic sums at circumferences l and 2l.
No interchange of conditionally convergent shifted mode sums. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
namespace SAQG.Full.Dynamics

private def parityIntEquiv : Bool × ℤ ≃ ℤ where
  toFun q := if q.1 then 2*q.2+1 else 2*q.2
  invFun n := (if n%2=0 then false else true,n/2)
  left_inv := by
    rintro ⟨b,n⟩
    cases b
    · change (if (2*n)%2=0 then false else true,(2*n)/2) = (false,n)
      rw [ite_eq_left (by omega : (2*n)%2=0)]
      congr 1
      omega
    · change (if (2*n+1)%2=0 then false else true,(2*n+1)/2) = (true,n)
      rw [ite_eq_right (by omega : (2*n+1)%2≠0)]
      congr 1
      omega
  right_inv := by
    intro n
    change (if (if n%2=0 then false else true) then 2*(n/2)+1 else 2*(n/2)) = n
    by_cases h : n%2=0 <;> simp [h] <;> omega

private theorem tsum_int_parity (f : ℤ → ℝ) (hf : Summable f) :
    (∑' z : ℤ, f z) = (∑' n : ℤ, f (2*n)) + ∑' n : ℤ, f (2*n+1) := by
  let F := f ∘ parityIntEquiv
  have hF : Summable F := hf.comp_injective parityIntEquiv.injective
  calc
    _ = ∑' q : Bool × ℤ, F q := (parityIntEquiv.tsum_eq f).symm
    _ = ∑' b : Bool, ∑' n : ℤ, F (b,n) := hF.tsum_prod
    _ = _ := by
      rw [tsum_fintype,Fintype.sum_bool]
      simp only [F,Function.comp_apply,parityIntEquiv,Equiv.coe_fn_mk,Bool.false_eq_true,↓reduceIte]
      ring

def antiperiodicAxialMomentum (l : ℝ) (n : ℤ) : ℝ := (2*Real.pi*(n:ℝ)+Real.pi)/l

private theorem doubledMomentum_even (l : ℝ) (n : ℤ) (hl : 0 < l) :
    periodicAxialMomentum (2*l) (2*n) = periodicAxialMomentum l n := by
  unfold periodicAxialMomentum
  push_cast
  field_simp

private theorem doubledMomentum_odd (l : ℝ) (n : ℤ) (hl : 0 < l) :
    periodicAxialMomentum (2*l) (2*n+1) = antiperiodicAxialMomentum l n := by
  unfold periodicAxialMomentum antiperiodicAxialMomentum
  push_cast
  field_simp

private theorem even_ringImage (P : PositiveRingHeat) (l : ℝ) (n : ℤ) :
    ringImage P (2*n) l = ringImage P n (2*l) := by
  unfold ringImage ringImageBody ringRadius
  apply integral_congr_ae
  filter_upwards with t
  push_cast
  congr 2
  ring

private theorem cosine_even_pi (n : ℤ) : Real.cos (((2*n:ℤ):ℝ)*Real.pi) = 1 := by
  rw [show ((2*n:ℤ):ℝ)*Real.pi = (n:ℝ)*(2*Real.pi) by push_cast; ring]
  exact Real.cos_int_mul_two_pi n

private theorem cosine_odd_pi (n : ℤ) : Real.cos (((2*n+1:ℤ):ℝ)*Real.pi) = -1 := by
  rw [show ((2*n+1:ℤ):ℝ)*Real.pi = (n:ℝ)*(2*Real.pi)+Real.pi by push_cast; ring]
  exact Real.cos_int_mul_two_pi_add_pi n

theorem ring_antiperiodic_image_doubling (P : PositiveRingHeat) (l : ℝ) (hl : 0 < l) :
    ringImageEnergy P Real.pi l = 2*ringImageEnergy P 0 (2*l)-ringImageEnergy P 0 l := by
  have hs : Summable (fun w : ℤ => ringImage P w l) := by
    simpa only [mul_zero,Real.cos_zero,one_mul] using windingEnergy_summable P 0 l hl
  have hπ := tsum_int_parity _ (windingEnergy_summable P Real.pi l hl)
  have h0 := tsum_int_parity _ hs
  simp only [cosine_even_pi,cosine_odd_pi,one_mul,neg_one_mul,tsum_neg,even_ringImage] at hπ
  simp only [even_ringImage] at h0
  unfold ringImageEnergy
  simp only [mul_zero,Real.cos_zero,one_mul]
  rw [hπ,h0]
  ring

theorem antiperiodic_loaded_square_root_hasSum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SpectralPort ι)
    (x a b δ l : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hl : 0 < l) :
    HasSum (fun n : ℤ => l⁻¹*axialSqrtMode S x a b (antiperiodicAxialMomentum l n))
      (ringImageEnergy (loadedAxialHeat S x a b δ ha hb hd hg) Real.pi l) := by
  let P := loadedAxialHeat S x a b δ ha hb hd hg
  let f := fun n : ℤ => (2*l)⁻¹*axialSqrtMode S x a b (periodicAxialMomentum (2*l) n)
  let e := fun n : ℤ => l⁻¹*axialSqrtMode S x a b (periodicAxialMomentum l n)
  let g := fun n : ℤ => l⁻¹*axialSqrtMode S x a b (antiperiodicAxialMomentum l n)
  have hf : HasSum f (ringImageEnergy P 0 (2*l)) :=
    periodic_loaded_square_root_hasSum S x a b δ (2*l) hx ha hb hd hg (by positivity)
  have he : HasSum e (ringImageEnergy P 0 l) :=
    periodic_loaded_square_root_hasSum S x a b δ l hx ha hb hd hg hl
  have hE (n : ℤ) : e n = 2*f (2*n) := by
    unfold e f
    rw [doubledMomentum_even l n hl]
    field_simp
  have hG (n : ℤ) : g n = 2*f (2*n+1) := by
    unfold g f
    rw [doubledMomentum_odd l n hl]
    field_simp
  have hgS : Summable g := by
    change Summable (fun n : ℤ => g n)
    simp_rw [hG]
    have H := hf.summable.comp_injective
      (show Function.Injective (fun n : ℤ => 2*n+1) from (by intro m n h; change 2*m+1=2*n+1 at h; omega))
    exact H.mul_left _
  have heq : (∑' n, g n) = ringImageEnergy P Real.pi l := by
    have H := tsum_int_parity f hf.summable
    have E : (∑' n, e n) = 2*(∑' n, f (2*n)) := by simp_rw [hE,tsum_mul_left]
    have G : (∑' n, g n) = 2*(∑' n, f (2*n+1)) := by simp_rw [hG,tsum_mul_left]
    rw [he.tsum_eq] at E
    rw [hf.tsum_eq] at H
    rw [ring_antiperiodic_image_doubling P l hl,G]
    linarith
  exact heq ▸ hgS.hasSum

#print axioms ring_antiperiodic_image_doubling
#print axioms antiperiodic_loaded_square_root_hasSum
end SAQG.Full.Dynamics
