import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! The weighted oscillatory estimate behind §30 (pw:time).
After taking three/four true derivatives of the subtracted amplitude,
the singular jet is of size x^(-1/2). Split at x=1/T rather than
integrating its nonintegrable next derivative through zero. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped Interval
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace SAQG.Full.Dynamics.Section30.Watson

def carrier (T : ℝ) : ℂ := (T : ℂ)*Complex.I
def phase (T x : ℝ) : ℂ := Complex.exp (carrier T*(x : ℂ))

theorem phase_norm (T x : ℝ) : ‖phase T x‖=1 := by
  have h : carrier T*(x:ℂ)=((T*x:ℝ):ℂ)*Complex.I := by unfold carrier; push_cast; ring
  unfold phase
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem phase_hasDerivAt (T x : ℝ) :
    HasDerivAt (phase T) (carrier T * phase T x) x := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (carrier T)).cexp
  change HasDerivAt (fun y : ℝ => Complex.exp (carrier T*(y:ℂ)))
    (carrier T*Complex.exp (carrier T*(x:ℂ))) x
  simpa [mul_comm] using h

theorem carrier_norm (T : ℝ) : ‖carrier T‖=|T| := by
  simp [carrier, norm_mul]

def oscillatoryHalfline (T a : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∫ x in Ioi a, f x * phase T x

theorem halfline_ibp (T a : ℝ) {f df : ℝ → ℂ} (left : ℂ)
    (h : ∀ x ∈ Ioi a, HasDerivAt f (df x) x)
    (hf : IntegrableOn (fun x => f x * phase T x) (Ioi a))
    (hd : IntegrableOn (fun x => df x * phase T x) (Ioi a))
    (hl : Tendsto (f*phase T) (𝓝[>] a) (𝓝 left))
    (hTop : Tendsto (f*phase T) atTop (𝓝 0)) :
    carrier T * oscillatoryHalfline T a f =
      -left - oscillatoryHalfline T a df := by
  have hp : ∀ x ∈ Ioi a, HasDerivAt (phase T) (carrier T*phase T x) x :=
    fun x _ => phase_hasDerivAt T x
  have eq : (fun x => f x * (carrier T * phase T x))
      = fun x => carrier T * (f x*phase T x) := by
    funext x; ring
  have hc : IntegrableOn (f * fun x => carrier T * phase T x) (Ioi a) := by
    change IntegrableOn (fun x => f x*(carrier T*phase T x)) (Ioi a)
    rw [eq]
    exact hf.const_mul _
  have hi := integral_Ioi_mul_deriv_eq_deriv_mul h hp hc hd hl hTop
  rw [eq,integral_const_mul,zero_sub] at hi
  exact hi

theorem initial_singular_bound (T a C : ℝ) (ha : 0<a) (_hC : 0≤C)
    {f : ℝ → ℂ} (h : ∀ x ∈ Ioc 0 a, ‖f x‖≤C*x^(-1/2:ℝ)) :
    ‖∫ x in (0:ℝ)..a, f x*phase T x‖ ≤ 2*C*a^(1/2:ℝ) := by
  have hg : IntervalIntegrable (fun x : ℝ => C*x^(-1/2:ℝ)) volume 0 a :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -1/2)).const_mul _
  calc
    ‖∫ x in (0:ℝ)..a, f x*phase T x‖ ≤ ∫ x in (0:ℝ)..a, C*x^(-1/2:ℝ) := by
      apply intervalIntegral.norm_integral_le_of_norm_le ha.le _ hg
      exact Eventually.of_forall fun x hx => by simpa [norm_mul, phase_norm] using h x hx
    _ = 2*C*a^(1/2:ℝ) := by
      rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num))]
      norm_num [show a≠0 from ha.ne']
      ring

theorem outer_singular_bound (T a C : ℝ) (hT : 0<T) (ha : 0<a)
    {f df : ℝ → ℂ} (h : ∀ x ∈ Ioi a, HasDerivAt f (df x) x)
    (hf : IntegrableOn (fun x => f x * phase T x) (Ioi a))
    (hdf : ∀ x ∈ Ioi a, ‖df x‖ ≤ C*x^(-3/2:ℝ))
    (hmeas : AEStronglyMeasurable (fun x => df x*phase T x) (volume.restrict (Ioi a)))
    (hl : Tendsto (f*phase T) (𝓝[>] a) (𝓝 (f a*phase T a)))
    (hTop : Tendsto (f*phase T) atTop (𝓝 0)) (haB : ‖f a‖ ≤ C*a^(-1/2:ℝ)) :
    ‖oscillatoryHalfline T a f‖ ≤ (3*C*a^(-1/2:ℝ))/T := by
  have hg : IntegrableOn (fun x : ℝ => C*x^(-3/2:ℝ)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) ha).const_mul _
  have hbound : ∀ᵐ x ∂volume.restrict (Ioi a), ‖df x*phase T x‖≤C*x^(-3/2:ℝ) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => by
      simpa [norm_mul,phase_norm] using hdf x hx)
  have hd : IntegrableOn (fun x => df x*phase T x) (Ioi a) :=
    hg.mono' hmeas hbound
  have hnorm : ‖oscillatoryHalfline T a df‖≤2*C*a^(-1/2:ℝ) := by
    calc
      ‖oscillatoryHalfline T a df‖ ≤ ∫ x in Ioi a, C*x^(-3/2:ℝ) :=
        norm_integral_le_of_norm_le hg hbound
      _ = 2*C*a^(-1/2:ℝ) := by
        rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) ha]
        norm_num
        ring
  have hweight : T*‖oscillatoryHalfline T a f‖ ≤ 3*C*a^(-1/2:ℝ) := by
    calc
      T*‖oscillatoryHalfline T a f‖ = ‖carrier T * oscillatoryHalfline T a f‖ := by
        rw [norm_mul,carrier_norm,abs_of_pos hT]
      _ = ‖-(f a*phase T a)-oscillatoryHalfline T a df‖ := by
        rw [halfline_ibp T a _ h hf hd hl hTop]
      _ ≤ ‖f a‖+‖oscillatoryHalfline T a df‖ := by
        simpa [norm_neg,norm_mul,phase_norm] using
          (norm_sub_le (-(f a*phase T a)) (oscillatoryHalfline T a df))
      _ ≤ 3*C*a^(-1/2:ℝ) := by nlinarith
  exact (le_div_iff₀ hT).2 (by simpa [mul_comm] using hweight)


theorem singular_fourier_bound (T C : ℝ) (hT : 0<T) (hC : 0≤C)
    {f df : ℝ → ℂ} (h : ∀ x>0, HasDerivAt f (df x) x)
    (hf : IntegrableOn (fun x => f x * phase T x) (Ioi 0))
    (ff : ∀ x>0, ‖f x‖≤C*x^(-1/2:ℝ))
    (dd : ∀ x>0, ‖df x‖≤C*x^(-3/2:ℝ))
    (hm : ∀ a>0, AEStronglyMeasurable (fun x => df x*phase T x) (volume.restrict (Ioi a)))
    (hl : ∀ a>0, Tendsto (f*phase T) (𝓝[>] a) (𝓝 (f a*phase T a)))
    (hTop : Tendsto (f*phase T) atTop (𝓝 0)) :
    ‖oscillatoryHalfline T 0 f‖ ≤ 5*C*T^(-1/2:ℝ) := by
  let a := T⁻¹
  have ha : 0<a := inv_pos.mpr hT
  have hf' : IntegrableOn (fun x => f x*phase T x) (Ioi a) :=
    hf.mono_set (Ioi_subset_Ioi ha.le)
  have hsplit := intervalIntegral.integral_interval_add_Ioi (a:=0) (b:=a) hf hf'
  have h1 := initial_singular_bound T a C ha hC (f:=f) (fun x hx => ff x hx.1)
  have h2 := outer_singular_bound T a C hT ha
    (fun x hx => h x (ha.trans hx)) hf' (fun x hx => dd x (ha.trans hx))
    (hm a ha) (hl a ha) hTop (ff a ha)
  have hpow1 : a^(1/2:ℝ)=T^(-1/2:ℝ) := by
    dsimp [a]
    rw [← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  have hpow2 : a^(-1/2:ℝ)/T=T^(-1/2:ℝ) := by
    dsimp [a]
    rw [← Real.rpow_neg_eq_inv_rpow]
    rw [show -(-1/2:ℝ)=1/2 by norm_num]
    rw [div_eq_mul_inv,← Real.rpow_neg_one T,← Real.rpow_add hT]
    congr 1
    ring
  have hsum : oscillatoryHalfline T 0 f =
      (∫ x in (0:ℝ)..a, f x*phase T x) + oscillatoryHalfline T a f :=
    hsplit.symm
  rw [hsum]
  apply (norm_add_le _ _).trans
  apply (add_le_add h1 h2).trans
  rw [hpow1, mul_div_assoc, hpow2]
  nlinarith

/-- Repeated half-line integration by parts is an exact identity,
before the singular last derivative is estimated. -/
theorem iterated_halfline_ibp
    (T : ℝ) (n : ℕ) (J : ℕ → ℝ → ℂ)
    (h : ∀ k<n, ∀ x>0, HasDerivAt (J k) (J (k+1) x) x)
    (hi : ∀ k≤n, IntegrableOn (fun x => J k x*phase T x) (Ioi 0))
    (h₀ : ∀ k<n, Tendsto ((J k)*phase T) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hTop : ∀ k<n, Tendsto ((J k)*phase T) atTop (𝓝 0)) :
    carrier T ^ n * oscillatoryHalfline T 0 (J 0) =
      (-1)^n * oscillatoryHalfline T 0 (J n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ineq : n<n+1 := Nat.lt_succ_self n
    have hi0 := ih (fun k hk => h k (hk.trans ineq))
      (fun k hk => hi k (hk.trans ineq.le)) (fun k hk => h₀ k (hk.trans ineq))
      (fun k hk => hTop k (hk.trans ineq))
    have step := halfline_ibp T 0 0 (f:=J n) (df:=J (n+1)) (h n ineq)
      (hi n ineq.le) (hi (n+1) le_rfl) (h₀ n ineq) (hTop n ineq)
    simp only [neg_zero,zero_sub] at step
    calc
      carrier T ^ (n+1) * oscillatoryHalfline T 0 (J 0) =
          carrier T * (carrier T ^ n * oscillatoryHalfline T 0 (J 0)) := by ring
      _ = (-1)^n * (carrier T * oscillatoryHalfline T 0 (J n)) := by rw [hi0]; ring
      _ = (-1)^(n+1) * oscillatoryHalfline T 0 (J (n+1)) := by rw [step]; ring


theorem iterated_singular_remainder_bound (T C : ℝ) (hT : 0<T) (hC : 0≤C)
    (n : ℕ) (J : ℕ → ℝ → ℂ) (df : ℝ → ℂ)
    (h : ∀ k<n, ∀ x>0, HasDerivAt (J k) (J (k+1) x) x)
    (hi : ∀ k≤n, IntegrableOn (fun x => J k x*phase T x) (Ioi 0))
    (h₀ : ∀ k<n, Tendsto ((J k)*phase T) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hTop : ∀ k<n, Tendsto ((J k)*phase T) atTop (𝓝 0))
    (hn : ∀ x>0, HasDerivAt (J n) (df x) x)
    (ff : ∀ x>0, ‖J n x‖≤C*x^(-1/2:ℝ))
    (dd : ∀ x>0, ‖df x‖≤C*x^(-3/2:ℝ))
    (hm : ∀ a>0, AEStronglyMeasurable (fun x => df x*phase T x) (volume.restrict (Ioi a)))
    (hl : ∀ a>0, Tendsto ((J n)*phase T) (𝓝[>] a) (𝓝 (J n a*phase T a)))
    (hnTop : Tendsto ((J n)*phase T) atTop (𝓝 0)) :
    ‖oscillatoryHalfline T 0 (J 0)‖ ≤ 5*C*T^(-(n:ℝ)-1/2) := by
  have step := congrArg norm (iterated_halfline_ibp T n J h hi h₀ hTop)
  have hp : T^n*‖oscillatoryHalfline T 0 (J 0)‖ =
      ‖oscillatoryHalfline T 0 (J n)‖ := by
    simpa [norm_mul,norm_pow,carrier_norm,abs_of_pos hT] using step
  have hm1 := singular_fourier_bound T C hT hC hn (hi n le_rfl) ff dd hm hl hnTop
  have divb : ‖oscillatoryHalfline T 0 (J 0)‖ ≤ (5*C*T^(-1/2:ℝ))/T^n :=
    (le_div_iff₀ (pow_pos hT _)).2 (by rwa [mul_comm, hp])
  calc
    _ ≤ _ := divb
    _ = 5*C*T^(-(n:ℝ)-1/2) := by
      rw [mul_div_assoc,div_eq_mul_inv,← Real.rpow_natCast T,
        ← Real.rpow_neg hT.le,← Real.rpow_add hT]
      congr 1
      ring

#print axioms iterated_singular_remainder_bound
#print axioms singular_fourier_bound
#print axioms iterated_halfline_ibp
#print axioms phase_norm
#print axioms phase_hasDerivAt
#print axioms halfline_ibp
#print axioms initial_singular_bound
#print axioms outer_singular_bound
end SAQG.Full.Dynamics.Section30.Watson
