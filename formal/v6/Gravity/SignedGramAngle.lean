import Gravity.FlatStarTransport
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Intrinsic log formula for one signed angle in the two-dimensional
Lorentzian normal plane. It records the orientation sign separately from
Gram lengths, tests the strict reference margins on the actual Kuhn rays,
and proves the cyclic identity for rays represented in a common frame. -/
namespace SAQG.Sections.Gravity.SignedGramAngle
open Set AffineStar
open scoped ContDiff BigOperators
noncomputable section

def orientedArea (u v : NVec ℝ) : ℝ := u.axis*v.time-u.time*v.axis

def plusNull (u : NVec ℝ) : ℝ := u.axis+u.time
def minusNull (u : NVec ℝ) : ℝ := u.axis-u.time

def rayRapidity (u : NVec ℝ) : ℝ :=
  (1/2:ℝ)*Real.log (plusNull u/minusNull u)

def gramDiscriminant (r s q : ℝ) : ℝ := q^2-r*s
def signedArea (positive : Bool) (r s q : ℝ) : ℝ :=
  if positive then Real.sqrt (gramDiscriminant r s q) else -Real.sqrt (gramDiscriminant r s q)

def signedAngle (positive : Bool) (r s q : ℝ) : ℝ :=
  (1/2:ℝ)*Real.log ((q+signedArea positive r s q)/(q-signedArea positive r s q))

theorem area_discriminant (u v : NVec ℝ) :
    (orientedArea u v)^2=gramDiscriminant (eta u u) (eta v v) (eta u v) := by
  unfold orientedArea gramDiscriminant eta
  ring

theorem null_nonzero (u : NVec ℝ) (h : 0 < eta u u) :
    plusNull u≠0 ∧ minusNull u≠0 := by
  have he : plusNull u*minusNull u=eta u u := by unfold plusNull minusNull eta; ring
  have hn : plusNull u*minusNull u≠0 := by rw [he]; exact h.ne'
  exact mul_ne_zero_iff.mp hn

theorem signed_area_eq (u v : NVec ℝ) (positive : Bool)
    (h : if positive then 0≤orientedArea u v else orientedArea u v≤0) :
    signedArea positive (eta u u) (eta v v) (eta u v)=orientedArea u v := by
  unfold signedArea
  rw [←area_discriminant,Real.sqrt_sq_eq_abs]
  cases positive
  · simp only [Bool.false_eq_true,if_false] at *
    rw [abs_of_nonpos h,neg_neg]
  · simp only [if_true] at *
    exact abs_of_nonneg h

/-- For rays already represented in one common normal chart, the intrinsic
Gram-and-orientation angle is the difference of their rapidity readings.
No arbitrary logarithm branch or unsigned dihedral angle is substituted. -/
theorem signed_angle_difference (u v : NVec ℝ) (positive : Bool)
    (hu : 0 < eta u u) (hv : 0 < eta v v)
    (h : if positive then 0≤orientedArea u v else orientedArea u v≤0) :
    signedAngle positive (eta u u) (eta v v) (eta u v) = rayRapidity v-rayRapidity u := by
  obtain ⟨huP,huM⟩ := null_nonzero u hu
  obtain ⟨hvP,hvM⟩ := null_nonzero v hv
  have hplus : eta u v+orientedArea u v=minusNull u*plusNull v := by
    unfold eta orientedArea plusNull minusNull; ring
  have hminus : eta u v-orientedArea u v=plusNull u*minusNull v := by
    unfold eta orientedArea plusNull minusNull; ring
  rw [signedAngle,signed_area_eq u v positive h,hplus,hminus,rayRapidity,rayRapidity,
    Real.log_div (mul_ne_zero huM hvP) (mul_ne_zero huP hvM),Real.log_mul huM hvP,
    Real.log_mul huP hvM,Real.log_div hvP hvM,Real.log_div huP huM]
  ring

theorem intrinsic_four_ray_cycle (v : Fin 4 → NVec ℝ) (s : Fin 4 → Bool)
    (h : ∀ i, 0<eta (v i) (v i))
    (o : ∀ i, if s i then 0≤orientedArea (v i) (v (i+1))
      else orientedArea (v i) (v (i+1))≤0) :
    ∑ i : Fin 4, signedAngle (s i) (eta (v i) (v i))
      (eta (v (i+1)) (v (i+1))) (eta (v i) (v (i+1)))=0 := by
  calc
    _ = ∑ i : Fin 4, (rayRapidity (v (i+1))-rayRapidity (v i)) :=
      Finset.sum_congr rfl fun i _ =>
        signed_angle_difference (v i) (v (i+1)) (s i) (h i) (h (i+1)) (o i)
    _ = 0 := by
      rw [Fin.sum_univ_four]
      change (rayRapidity (v 1)-rayRapidity (v 0))+(rayRapidity (v 2)-rayRapidity (v 1))+
        (rayRapidity (v 3)-rayRapidity (v 2))+(rayRapidity (v 0)-rayRapidity (v 3))=0
      ring

theorem actual_reference_discriminant (c : Bool×Bool) :
    0 < gramDiscriminant
      (lorentz (normalRay c true) (normalRay c true))
      (lorentz (normalRay c false) (normalRay c false))
      (lorentz (normalRay c true) (normalRay c false)) := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;>
    norm_num [gramDiscriminant,normalRay,projectU,projectV,hU,hV,vertex,order,lorentz,d4,tilt]

theorem signedAngle_contDiff {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (n : ℕ∞ω) (positive : Bool) (r s q : P → ℝ)
    (hr : ContDiff ℝ n r) (hs : ContDiff ℝ n s) (hq : ContDiff ℝ n q)
    (margin : ∀ p, 0<gramDiscriminant (r p) (s p) (q p) ∧ 0<r p ∧ 0<s p) :
    ContDiff ℝ n (fun p => signedAngle positive (r p) (s p) (q p)) := by
  let V := fun p => signedArea positive (r p) (s p) (q p)
  have hD : ContDiff ℝ n (fun p => gramDiscriminant (r p) (s p) (q p)) :=
    (hq.pow 2).sub (hr.mul hs)
  have hV : ContDiff ℝ n V := by
    have h := hD.sqrt (fun p => (margin p).1.ne')
    cases positive
    · exact h.neg
    · exact h
  have hsquare (p : P) : (V p)^2=gramDiscriminant (r p) (s p) (q p) := by
    have h := Real.sq_sqrt (margin p).1.le
    cases positive <;> simpa [V,signedArea] using h
  have hprod (p : P) : (q p+V p)*(q p-V p)=r p*s p := by
    have h := hsquare p
    unfold gramDiscriminant at h
    nlinarith only [h]
  have hn (p : P) : q p+V p≠0 ∧ q p-V p≠0 := by
    apply mul_ne_zero_iff.mp
    rw [hprod]
    exact mul_ne_zero (margin p).2.1.ne' (margin p).2.2.ne'
  have hh := ((hq.add hV).div (hq.sub hV) (fun p => (hn p).2)).log
    (fun p => div_ne_zero (hn p).1 (hn p).2)
  exact contDiff_const.mul hh

end
end SAQG.Sections.Gravity.SignedGramAngle
