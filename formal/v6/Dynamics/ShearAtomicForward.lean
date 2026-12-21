import Dynamics.ShearReleasedAtomicSigns
import Release.AtomicInversion
import Mathlib.Analysis.Analytic.Uniqueness

/-! §15.1 finite released→clamped via an exact reciprocal-frequency shift.
The already established *opposite* inversion theorem is applied to a
different, nondegenerate scalar argument. True inverse mass/residue signs
are derived rather than bundled into a hypothesis on the released law. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter SAQG.Release.AtomicInversion
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 780000

def shiftedReleasedDen {n : ℕ} (A : Atomic n) (z : ℝ) : ℝ :=
  A.reserve+∑ i, A.line i*(z/(1+(A.mass i-1)*z))

private theorem shifted_released_den_pos {n : ℕ} (A : Atomic n)
    (H : 0<A.reserve) (G : ∀ i,1≤A.mass i) {z : ℝ} (Z : 0≤z) :
    0<shiftedReleasedDen A z := by
  unfold shiftedReleasedDen
  refine add_pos_of_pos_of_nonneg H (Finset.sum_nonneg (fun i _=>?_))
  have h : 0≤A.mass i-1 := sub_nonneg.2 (G i)
  positivity [(A.line_pos i).le,Z,h]

private theorem shifted_released_den_read {n : ℕ} (A : Atomic n)
    (G : ∀ i,1≤A.mass i) {z : ℝ} (Z : 0<z) :
    shiftedReleasedDen A z=clamped A (1-z⁻¹) := by
  unfold shiftedReleasedDen clamped
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : 0≤A.mass i-1 := sub_nonneg.2 (G i)
  have L : 0<1+(A.mass i-1)*z := by positivity
  have U : 0<A.mass i-(1-z⁻¹) := by linarith [inv_pos.2 Z]
  have T : z*(A.mass i-(1-z⁻¹))=1+(A.mass i-1)*z := by
    field_simp [Z.ne']
    ring
  have Q : z/(1+(A.mass i-1)*z)=(A.mass i-(1-z⁻¹))⁻¹ := by
    rw [←one_div]
    exact (div_eq_div_iff L.ne' U.ne').2 (by simpa only [one_mul] using T)
  rw [Q,div_eq_mul_inv]

private theorem shifted_released_den_analytic {n : ℕ} (A : Atomic n)
    (H : 0<A.reserve) (G : ∀ i,1≤A.mass i) {z : ℝ} (Z : 0≤z) :
    AnalyticAt ℝ (fun z=>(shiftedReleasedDen A z)⁻¹) z := by
  apply AnalyticAt.inv _ (shifted_released_den_pos A H G Z).ne'
  unfold shiftedReleasedDen
  apply analyticAt_const.add
  apply Finset.analyticAt_fun_sum
  intro i _
  have L : 0<1+(A.mass i-1)*z := by positivity [sub_nonneg.2 (G i),Z]
  have D : AnalyticAt ℝ (fun a : ℝ => 1+(A.mass i-1)*a) z :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  exact analyticAt_const.mul (analyticAt_id.div D L.ne')

/-- Every normalized shifted positive finite released law has a nonnegative
constant plus a positive clamped pole sum. Includes an optional nonzero
instantaneous compliance term in the original released law: such a term is an
A.mass=1 endpoint in these reciprocal coordinates, not an inverse gap premise. -/
theorem shifted_released_inverse_positive_atomic {n : ℕ} (A : Atomic n)
    (H : 0<A.reserve) (G : ∀ i,1≤A.mass i) :
    ∃ c≥0, ∃ (s w : Fin (n+1)→ℝ), (∀ i,0<s i ∧ 0<w i) ∧
    (c+∑ i,w i=A.reserve⁻¹) ∧
      ∀ z>0, (shiftedReleasedDen A z)⁻¹=c+∑ i, w i*(s i/(s i+z)) := by
  obtain ⟨r,_,R,Rl,W,eq⟩ := reserved_atomic_inversion A 1 zero_lt_one H
  have R1 (i : Fin (n+1)) : 1<r i := by
    induction i using Fin.lastCases with
    | last => exact (G _).trans_lt Rl
    | cast i => exact (G _).trans_lt (R i).1
  let u := fun i=>inverseWeight A 1 (r i)
  let e := fun i=>r i-1
  let s := fun i=>(e i)⁻¹
  let w := fun i=>u i*(r i/e i)
  let c := (1:ℝ)-∑ i,u i/e i
  let f := fun z=>(shiftedReleasedDen A z)⁻¹
  let g := fun z=>c+∑ i,w i*(s i/(s i+z))
  have E (i : Fin (n+1)) : 0<e i := sub_pos.2 (R1 i)
  have S (i : Fin (n+1)) : 0<s i := inv_pos.2 (E i)
  have RP (i : Fin (n+1)) : 0<r i := zero_lt_one.trans (R1 i)
  have WW (i : Fin (n+1)) : 0<w i := mul_pos (W i) (div_pos (RP i) (E i))
  have L (z : ℝ) (Z : 0<z) (Z1 : z<1) : f z=g z := by
    let p := z⁻¹-1
    have P : 0<p := sub_pos.2 (by simpa using (one_lt_inv₀ Z).2 Z1)
    have eq0 := congrArg (fun t : ℝ => p*t) (eq p P)
    have rread : -p=1-z⁻¹ := by unfold p; ring
    unfold released at eq0
    rw [rread,←shifted_released_den_read A G Z] at eq0
    simp only [one_mul,mul_add,Finset.mul_sum] at eq0
    rw [mul_inv_cancel₀ P.ne'] at eq0
    have PP := (shifted_released_den_pos A H G Z.le).ne'
    have fP : p*(p*shiftedReleasedDen A z)⁻¹=f z := by unfold f; field_simp [P.ne',PP]
    rw [fP] at eq0
    rw [eq0]
    have A1 (i : Fin (n+1)) : p*(u i/(p+r i))= -u i/e i+w i*(s i/(s i+z)) := by
      have P1 : 0<p+r i := add_pos P (RP i)
      have E1 : 0<s i+z := add_pos (S i) Z
      have pZ : p*z=1-z := by unfold p; field_simp [Z.ne']
      have pZ2 : (p+r i)*z=1+e i*z := by unfold e; rw [add_mul,pZ]; ring
      have g2 : p/(p+r i)=(1-z)/(1+e i*z) := by
        have Z2 : 0<1+e i*z := by positivity [E i]
        rw [←pZ,←pZ2]
        field_simp [Z.ne',P1.ne']
      rw [show p*(u i/(p+r i))=u i*(p/(p+r i)) by ring,g2]
      have S2 : s i/(s i+z)=(1+e i*z)⁻¹ := by
        have Z2 : 0<1+e i*z := by positivity [E i]
        have K : s i*(1+e i*z)=s i+z := by
          unfold s
          rw [mul_add,mul_one,←mul_assoc,inv_mul_cancel₀ (E i).ne',one_mul]
        rw [←one_div]
        exact (div_eq_div_iff E1.ne' Z2.ne').2 (by simpa only [one_mul] using K)
      rw [S2,neg_div]
      let d := 1+e i*z
      have d0 : 0<d := by unfold d; positivity [E i]
      change u i*((1-z)/d)=-(u i/e i)+(u i*(r i/e i))*d⁻¹
      have d' : d=1+e i*z := rfl
      have R' : r i=1+e i := by unfold e; ring
      field_simp [d0.ne',(E i).ne']
      rw [d',R']
      ring
    change 1+∑ i,p*(u i/(p+r i))=g z
    simp_rw [A1]
    simp_rw [neg_div]
    rw [Finset.sum_add_distrib,Finset.sum_neg_distrib]
    unfold g c
    ring
  have FA : AnalyticOnNhd ℝ f (Ioi (0:ℝ)) := fun z Z =>
    shifted_released_den_analytic A H G Z.le
  have GA : AnalyticOnNhd ℝ g (Ioi (0:ℝ)) := by
    intro z Z
    unfold g
    apply analyticAt_const.add
    apply Finset.analyticAt_fun_sum
    intro i _
    have J : AnalyticAt ℝ (fun a : ℝ => s i+a) z := analyticAt_const.add analyticAt_id
    exact analyticAt_const.mul (analyticAt_const.div J (add_pos (S i) Z).ne')
  have Eq : Set.EqOn f g (Ioi (0:ℝ)) := by
    apply FA.eqOn_of_preconnected_of_eventuallyEq GA (convex_Ioi (0:ℝ)).isPreconnected
      (z₀:=(1/2:ℝ)) (by norm_num : (1/2:ℝ)∈Ioi 0)
    filter_upwards [Ioo_mem_nhds (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)] with z Z
    exact L z Z.1 Z.2
  have tail : Tendsto g atTop (𝓝 c) := by
    unfold g
    have J (i : Fin (n+1)) : Tendsto (fun z=>w i*(s i/(s i+z))) atTop (𝓝 0) := by
      have D : Tendsto (fun z : ℝ=>s i+z) atTop atTop := by
        apply tendsto_atTop.2
        intro x
        filter_upwards [eventually_ge_atTop (x-s i)] with z Z
        linarith
      simpa only [mul_zero] using ((tendsto_const_nhds (x:=s i)).div_atTop D).const_mul (w i)
    simpa only [Finset.sum_const_zero,add_zero] using (tendsto_finsetSum Finset.univ (fun i _=>J i)).const_add c
  have C : 0≤c := by
    apply ge_of_tendsto tail
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z Z
    rw [←Eq Z]
    exact inv_nonneg.2 (shifted_released_den_pos A H G Z.le).le
  have At0 : g 0=f 0 := by
    have X : ContinuousAt f 0 := (shifted_released_den_analytic A H G le_rfl).continuousAt
    have Y : AnalyticAt ℝ g 0 := by
      unfold g
      apply analyticAt_const.add
      apply Finset.analyticAt_fun_sum
      intro i _
      have J : AnalyticAt ℝ (fun a : ℝ => s i+a) 0 := analyticAt_const.add analyticAt_id
      have NN : s i+(0:ℝ)≠0 := by rw [add_zero]; exact (S i).ne'
      exact analyticAt_const.mul (analyticAt_const.div J NN)
    have Z := X.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    have W0 := Y.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    have H0 : f=ᶠ[𝓝[>] (0:ℝ)] g := by
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz using Eq hz
    exact tendsto_nhds_unique W0 (Z.congr' H0)
  refine ⟨c,C,s,w,fun i=>⟨S i,WW i⟩,?_,fun z Z=>Eq Z⟩
  simpa [g,f,shiftedReleasedDen,show ∀ i,s i≠0 from fun i=>(S i).ne'] using At0

/-- Forward inversion for arbitrary strictly ordered finite nonnegative reciprocal
squared frequencies y_i=1/t_i and true positive strengths b_i=w_i/t_i.
The optional y_i=0 term is precisely d*z. The constant r is the given
massless inverse residue 1/F, not a fitted parameter. -/
theorem actual_finite_released_positive_inverse (n : ℕ)
    (r : ℝ) (e b : Fin (n+1)→ℝ)
    (R : 0<r) (E : StrictMono e) (E0 : ∀ i,0≤e i) (B : ∀ i,0<b i) :
    ∃ c≥0, ∃ (s w : Fin (n+1)→ℝ), (∀ i,0<s i∧0<w i) ∧
      (c+∑ i,w i=r⁻¹) ∧
      ∀ z>0,(r+∑ i,b i*(z/(1+e i*z)))⁻¹=c+∑ i,w i*(s i/(s i+z)) := by
  let C := r+∑ i,b i/(1+e i)
  have C0 : 0<C := by
    unfold C
    exact add_pos_of_pos_of_nonneg R (Finset.sum_nonneg fun i _ =>
      div_nonneg (B i).le (by positivity [E0 i]))
  let A : Atomic n :=
    {mass := fun i => 1+e i
     line := fun i => b i/C
     reserve := r/C
     ordered := fun _ _ h=>add_lt_add_right (E h) 1
     mass_pos := fun i => by have := E0 i; linarith
     line_pos := fun i => div_pos (B i) C0
     reserve_nonneg := (div_pos R C0).le
     norm := by
       have Q (i : Fin (n+1)) : b i/C/(1+e i)=C⁻¹*(b i/(1+e i)) := by ring
       simp_rw [Q]
       rw [←Finset.mul_sum,div_eq_mul_inv,mul_comm r,←mul_add]
       exact inv_mul_cancel₀ C0.ne'}
  have AR : 0<A.reserve := div_pos R C0
  have AE (i : Fin (n+1)) : 1≤A.mass i := by
    change 1≤1+e i
    linarith [E0 i]
  obtain ⟨c,Hc,s,w,W,S,T⟩ := shifted_released_inverse_positive_atomic A AR AE
  refine ⟨c/C,div_nonneg Hc C0.le,s,(fun i=>w i/C),
    fun i=>⟨(W i).1,div_pos (W i).2 C0⟩,?_,?_⟩
  · have K : ∑ i,w i/C=(∑ i,w i)/C := (Finset.sum_div _ _ _).symm
    rw [K,←add_div,S]
    change (r/C)⁻¹/C=r⁻¹
    field_simp [R.ne',C0.ne']
  · intro z Z
    have D : shiftedReleasedDen A z=(r+∑ i,b i*(z/(1+e i*z)))/C := by
      unfold shiftedReleasedDen
      change r/C+∑ i,(b i/C)*(z/(1+(1+e i-1)*z))=_
      have P (i : Fin (n+1)) : 1+e i-1=e i := by ring
      simp_rw [P]
      rw [add_div,Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have Q := T z Z
    rw [D] at Q
    rw [inv_div] at Q
    have QQ := congrArg (fun x : ℝ => x/C) Q
    have N : c/C+∑ i,w i/C*(s i/(s i+z))=(c+∑ i,w i*(s i/(s i+z)))/C := by
      rw [add_div,Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [N,←QQ]
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc,mul_comm _ C⁻¹,←mul_assoc,
      mul_inv_cancel₀ C0.ne',one_mul]

#print axioms actual_finite_released_positive_inverse
#print axioms shifted_released_inverse_positive_atomic
end
end SAQG.Full.Dynamics
