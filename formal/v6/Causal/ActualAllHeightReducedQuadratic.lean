import Causal.ActualAllHeightSourceIntervals
import Causal.ActualAllHeightPerturbedCuts

/-! The true homogeneous action Hessian on the source's one-pair
section, with the actual pole eliminated in the quadratic germ.
No equality of distinct measured boundary phases is imposed. -/
namespace SAQG.Causal.FacetTransport
open ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2000000

def actualHeightHessian (c : ℝ) (a : RegisteredOpenHinge→ℝ) (d : NorthLengthVariation) :
    NorthLengthVariation→L[ℝ]NorthLengthVariation→L[ℝ]ℝ :=
  fderiv ℝ (fderiv ℝ (actualRegisteredTotal c a)) d

theorem actual_height_hessian_reads_directional (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (d : NorthLengthVariation) (C : ClosedBranchAt d) (B : ExteriorBranchAt d)
    (u v : NorthLengthVariation) :
    actualHeightHessian c a d u v = fderiv ℝ (fun q => lengthDirectional (actualRegisteredTotal c a) q v) d u := by
  have D : DifferentiableAt ℝ (fderiv ℝ (actualRegisteredTotal c a)) d :=
    ((actual_registered_total_smooth 2 d C B c a).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have E := (D.hasFDerivAt.clm_apply (hasFDerivAt_const v d)).fderiv
  have Q := congrArg (fun L : NorthLengthVariation→L[ℝ]ℝ => L u) E
  simpa [actualHeightHessian,lengthDirectional] using Q.symm

theorem actual_height_hessian_swap (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (d : NorthLengthVariation) (C : ClosedBranchAt d) (B : ExteriorBranchAt d)
    (u v : NorthLengthVariation) :
    actualHeightHessian c a d u v=actualHeightHessian c a d v u :=
  ((actual_registered_total_smooth 2 d C B c a).isSymmSndFDerivAt (by simp)) u v

private theorem actual_physical_slice_is_height_control (b : Bool) (x y q r p : ℝ) :
    actualRealHeightSlice b x y (q,r) p =
      (x*q)•actualHeightControl b 1+(y*r)•actualHeightControl b 2+p•northPoleImpulse := by
  cases b with
  | false => exact direct_chronological_linear_slice_value ((x*q,y*r),p)
  | true => exact second_chronological_linear_slice_value ((x*q,y*r),p)

def actualHeightInSelf (x y c : ℝ) (a : RegisteredOpenHinge→ℝ) (b : Bool) : ℝ :=
  actualHeightHessian c a (heightRegistration x y) (actualHeightControl b 1) (actualHeightControl b 1)

def actualHeightOutSelf (x y c : ℝ) (a : RegisteredOpenHinge→ℝ) (b : Bool) : ℝ :=
  actualHeightHessian c a (heightRegistration x y) (actualHeightControl b 2) (actualHeightControl b 2)

def actualHeightQuadratic (x y c : ℝ) (a : RegisteredOpenHinge→ℝ) (b : Bool)
    (q r p : ℝ) : ℝ :=
  let w := actualRealHeightSlice b x y (q,r) p
  actualHeightHessian c a (heightRegistration x y) w w/2

theorem actual_height_quadratic_reads_rows {x y : ℝ} (W : x<y)
    (B : ExteriorBranchAt (heightRegistration x y)) (c : ℝ) (a : RegisteredOpenHinge→ℝ)
    (b : Bool) (q r p : ℝ) :
    let L := actualHeightInSelf x y c a b
    let R := actualHeightOutSelf x y c a b
    let A := actualAllHeightPoleRow x y c 0
    let J := actualAllHeightPoleRow x y c 1
    let K := actualAllHeightPoleRow x y c 2
    actualHeightQuadratic x y c a b q r p =
      (L*(x*q)^2+R*(y*r)^2+A*p^2)/2+J*(x*q)*p+K*(y*r)*p := by
  let d := heightRegistration x y
  let C : ClosedBranchAt d := actual_all_height_closed_branch W
  let H := actualHeightHessian c a d
  let i := actualHeightControl b 1
  let j := actualHeightControl b 2
  let u := northPoleImpulse
  have Zi : H j i=0 := by
    change actualHeightHessian c a d j i=0
    rw [actual_height_hessian_reads_directional c a d C B]
    change lengthDirectional (fun q => lengthDirectional (actualRegisteredTotal c a) q i) d j=0
    cases b
    · exact exact_actual_direct_raw_mixed_zero d C B c a
    · exact exact_actual_swapped_raw_mixed_zero d C B c a
  have Zj : H i j=0 := (actual_height_hessian_swap c a d C B i j).trans Zi
  have P (k : Fin 3) : H (actualHeightControl b k) u=actualAllHeightPoleRow x y c k := by
    change actualHeightHessian c a d _ _=_
    rw [actual_height_hessian_reads_directional c a d C B]
    exact exact_actual_all_height_pole_rows W B b c a k
  have U : actualHeightControl b 0=u := chron_control_zero (heightMarkSpan b)
  have A : H u u=actualAllHeightPoleRow x y c 0 :=
    (congrArg (fun w : NorthLengthVariation => H w u) U.symm).trans (P 0)
  have J : H i u=actualAllHeightPoleRow x y c 1 := P 1
  have K : H j u=actualAllHeightPoleRow x y c 2 := P 2
  have J' : H u i=actualAllHeightPoleRow x y c 1 := (actual_height_hessian_swap c a d C B u i).trans J
  have K' : H u j=actualAllHeightPoleRow x y c 2 := (actual_height_hessian_swap c a d C B u j).trans K
  unfold actualHeightQuadratic
  rw [actual_physical_slice_is_height_control]
  change H ((x*q)•i+(y*r)•j+p•u) ((x*q)•i+(y*r)•j+p•u)/2=_
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,Zi,Zj,A,J,K,J',K',mul_zero,zero_add,add_zero]
  change _ = (H i i*(x*q)^2+H j j*(y*r)^2+actualAllHeightPoleRow x y c 0*p^2)/2+
    actualAllHeightPoleRow x y c 1*(x*q)*p+actualAllHeightPoleRow x y c 2*(y*r)*p
  ring

def actualHeightLinearPole (x y c q r : ℝ) : ℝ :=
  -(actualAllHeightPoleRow x y c 1*(x*q)+actualAllHeightPoleRow x y c 2*(y*r))/actualAllHeightPoleRow x y c 0

theorem actual_height_quadratic_pole_stationary_iff {x y c : ℝ} (hx : 0<x) (W : x<y) (hc : 0<c)
    (B : ExteriorBranchAt (heightRegistration x y)) (a : RegisteredOpenHinge→ℝ) (b : Bool) (q r p : ℝ) :
    deriv (actualHeightQuadratic x y c a b q r) p = 0 ↔ p=actualHeightLinearPole x y c q r := by
  let L := actualHeightInSelf x y c a b
  let R := actualHeightOutSelf x y c a b
  let A := actualAllHeightPoleRow x y c 0
  let J := actualAllHeightPoleRow x y c 1
  let K := actualAllHeightPoleRow x y c 2
  have N : A≠0 := (actual_all_height_pole_negative x y c hx W hc).ne
  have E : actualHeightQuadratic x y c a b q r =
      fun v => (L*(x*q)^2+R*(y*r)^2+A*v^2)/2+J*(x*q)*v+K*(y*r)*v := by
    funext v
    exact actual_height_quadratic_reads_rows W B c a b q r v
  have P1 := ((hasDerivAt_const p (L*(x*q)^2+R*(y*r)^2)).add
    (((hasDerivAt_id p).pow 2).const_mul A)).div_const 2
  have P2 := (hasDerivAt_id p).const_mul (J*(x*q))
  have P3 := (hasDerivAt_id p).const_mul (K*(y*r))
  have P := (P1.add P2).add P3
  have Q : HasDerivAt
      (fun v : ℝ => (L*(x*q)^2+R*(y*r)^2+A*v^2)/2+J*(x*q)*v+K*(y*r)*v)
      ((0+A*(2*p^1*1))/2+J*(x*q)*1+K*(y*r)*1) p := by
    let f (v : ℝ) := (L*(x*q)^2+R*(y*r)^2+A*v^2)/2
    let g (v : ℝ) := J*(x*q)*v
    let h (v : ℝ) := K*(y*r)*v
    have EP : f+g+h=(fun v : ℝ => (L*(x*q)^2+R*(y*r)^2+A*v^2)/2+J*(x*q)*v+K*(y*r)*v) := rfl
    have P' : HasDerivAt (f+g+h)
        ((0+A*(((2:ℕ):ℝ)*p^(2-1)*1))/2+J*(x*q)*1+K*(y*r)*1) p := P
    rw [EP] at P'
    simpa using P'
  rw [E,Q.deriv]
  change (0+A*(2*p^1*1))/2+J*(x*q)*1+K*(y*r)*1=0 ↔
    p= -(J*(x*q)+K*(y*r))/A
  rw [eq_div_iff N]
  constructor <;> intro H <;> linarith [show (0+A*(2*p^1*1))/2=A*p by ring]

def actualHeightEntrancePhase (x y c : ℝ) (hx : 0<x) (W : x<y) (hc : 0<c)
    (a : RegisteredOpenHinge→ℝ) (b : Bool) (q : ℝ) : ℝ :=
  ((1/(actualFiniteHeightStep x y c hx W hc).tau)-
    x^2*(actualHeightInSelf x y c a b-(actualAllHeightPoleRow x y c 1)^2/actualAllHeightPoleRow x y c 0))*q^2/2

def actualHeightExitPhase (x y c : ℝ) (hx : 0<x) (W : x<y) (hc : 0<c)
    (a : RegisteredOpenHinge→ℝ) (b : Bool) (q : ℝ) : ℝ :=
  (y^2*(actualHeightOutSelf x y c a b-(actualAllHeightPoleRow x y c 2)^2/actualAllHeightPoleRow x y c 0)-
    1/(actualFiniteHeightStep x y c hx W hc).tau)*q^2/2

theorem actual_height_reduced_quadratic_phase_split {x y c : ℝ} (hx : 0<x) (W : x<y) (hc : 0<c)
    (B : ExteriorBranchAt (heightRegistration x y)) (a : RegisteredOpenHinge→ℝ) (b : Bool) (q r : ℝ) :
    actualHeightQuadratic x y c a b q r (actualHeightLinearPole x y c q r) =
      actualHeightExitPhase x y c hx W hc a b r-actualHeightEntrancePhase x y c hx W hc a b q+
        (r-q)^2/(2*(actualFiniteHeightStep x y c hx W hc).tau) := by
  let S := actualFiniteHeightStep x y c hx W hc
  let L := actualHeightInSelf x y c a b
  let R := actualHeightOutSelf x y c a b
  let A := actualAllHeightPoleRow x y c 0
  let J := actualAllHeightPoleRow x y c 1
  let K := actualAllHeightPoleRow x y c 2
  let p := actualHeightLinearPole x y c q r
  have N : A≠0 := (actual_all_height_pole_negative x y c hx W hc).ne
  have M : -(J*K)/A=S.mixed := exact_actual_height_schur_to_source x y c hx W hc
  have M' : 1/S.tau= x*y*J*K/A := by
    have F : 1/S.tau= -x*y*S.mixed := by
      change 1/(-(1:ℝ)/(x*y*S.mixed))=_
      field_simp [hx.ne',(hx.trans W).ne',S.mixed_neg.ne]
    rw [F,← M]
    ring
  rw [actual_height_quadratic_reads_rows W B c a b]
  change (L*(x*q)^2+R*(y*r)^2+A*p^2)/2+J*(x*q)*p+K*(y*r)*p =
    (y^2*(R-K^2/A)-1/S.tau)*r^2/2-((1/S.tau)-x^2*(L-J^2/A))*q^2/2+
      (r-q)^2/(2*S.tau)
  have U : (r-q)^2/(2*S.tau)=(r-q)^2*(1/S.tau)/2 := by ring
  rw [U,M']
  change (L*(x*q)^2+R*(y*r)^2+A*(-(J*(x*q)+K*(y*r))/A)^2)/2+
    J*(x*q)*(-(J*(x*q)+K*(y*r))/A)+K*(y*r)*(-(J*(x*q)+K*(y*r))/A)=_
  field_simp [N]
  ring

#print axioms actual_height_hessian_reads_directional
#print axioms actual_height_quadratic_reads_rows
#print axioms actual_height_quadratic_pole_stationary_iff
#print axioms actual_height_reduced_quadratic_phase_split
end
end SAQG.Causal.FacetTransport
