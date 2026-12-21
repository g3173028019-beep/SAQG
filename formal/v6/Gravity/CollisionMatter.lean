import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! Original §28 (7679–7754). The matter functional really varies the three
independent symmetric inverse-metric directions before choosing the null components.
The regular loaded trajectory components are recovered from its actual induced
null constraints, not identified with the independent axial beacon rate. -/
namespace SAQG.Sections.Gravity.Collision
noncomputable section

/-- A regular physical area-scaled null patch at one point. m=e^(2σ)
is the square-free null density and N=nT is the fixed carried tension. -/
structure MatterPoint where
  m : ℝ
  N : ℝ
  p : ℝ
  q : ℝ
  m_pos : 0 < m
  N_nonneg : 0 ≤ N
  branch : |p*q| < 1

def MatterPoint.Yu (P : MatterPoint) : ℝ := Real.sqrt (2*P.m)*P.p/(1+P.p*P.q)
def MatterPoint.Yv (P : MatterPoint) : ℝ := Real.sqrt (2*P.m)*P.q/(1+P.p*P.q)
def MatterPoint.D (P : MatterPoint) : ℝ := 1-P.p^2*P.q^2
def MatterPoint.Juu (P : MatterPoint) : ℝ := (2*P.N*P.m/P.D)*P.p^2
def MatterPoint.Jvv (P : MatterPoint) : ℝ := (2*P.N*P.m/P.D)*P.q^2
def MatterPoint.Juv (P : MatterPoint) : ℝ := (2*P.N*P.m/P.D)*(P.p^2*P.q^2)

theorem MatterPoint.denoms (P : MatterPoint) :
    0 < 1+P.p*P.q ∧ 0 < 1-P.p*P.q ∧ 0 < P.D := by
  have L := abs_lt.mp P.branch
  have A : 0<1+P.p*P.q := by linarith
  have B : 0<1-P.p*P.q := by linarith
  exact ⟨A,B,by unfold MatterPoint.D; nlinarith [mul_pos A B]⟩

theorem MatterPoint.loaded_root (P : MatterPoint) :
    Real.sqrt (1-2/P.m*P.Yu*P.Yv)=(1-P.p*P.q)/(1+P.p*P.q) := by
  have J := P.denoms
  have hm := P.m_pos
  have R : 0≤(1-P.p*P.q)/(1+P.p*P.q) := (div_pos J.2.1 J.1).le
  have SQ : Real.sqrt (2*P.m)^2=2*P.m := Real.sq_sqrt (by positivity)
  have E : 1-2/P.m*P.Yu*P.Yv=((1-P.p*P.q)/(1+P.p*P.q))^2 := by
    unfold MatterPoint.Yu MatterPoint.Yv
    field_simp [P.m_pos.ne',J.1.ne']
    nlinarith [congrArg (fun t : ℝ=>t*(P.p*P.q)) SQ]
  rw [E,Real.sqrt_sq R]

/-- Actual rest-subtracted determinant density, along the arbitrary variation
of inverse uu, vv and uv coefficients (the two uv entries vary together). -/
def MatterPoint.excess (P : MatterPoint) (a b c t : ℝ) : ℝ :=
  -P.N * (Real.sqrt ((t*c-P.m⁻¹)^2-(t*a)*(t*b)))⁻¹ *
    (Real.sqrt (1+(t*a)*P.Yu^2+2*(t*c-P.m⁻¹)*P.Yu*P.Yv+(t*b)*P.Yv^2)-1)

private theorem stress_from_invariant_root (P : MatterPoint)
    (S : ℝ) (E : S=(1-P.p*P.q)/(1+P.p*P.q)) :
    P.Juu=P.N*P.Yu^2/S ∧ P.Jvv=P.N*P.Yv^2/S ∧
      P.Juv=P.N*(P.Yu*P.Yv/S+P.m*(S-1)) := by
  have Q := P.denoms
  have hm := P.m_pos
  have SQ : Real.sqrt (2*P.m)^2=2*P.m := Real.sq_sqrt (by positivity)
  have ED : P.D=(1+P.p*P.q)*(1-P.p*P.q) := by unfold MatterPoint.D; ring
  have UV : P.Yu*P.Yv=2*P.m*P.p*P.q/(1+P.p*P.q)^2 := by
    unfold MatterPoint.Yu MatterPoint.Yv
    calc
      _ = Real.sqrt (2*P.m)^2*P.p*P.q/(1+P.p*P.q)^2 := by
        simp only [div_mul_div_comm,pow_two]
        congr 1
        ring
      _ = _ := by rw [SQ]
  refine ⟨?_,?_,?_⟩
  · unfold MatterPoint.Juu MatterPoint.Yu
    rw [E,ED,div_pow,mul_pow,SQ]
    field_simp [Q.1.ne',Q.2.1.ne']
  · unfold MatterPoint.Jvv MatterPoint.Yv
    rw [E,ED,div_pow,mul_pow,SQ]
    field_simp [Q.1.ne',Q.2.1.ne']
  · unfold MatterPoint.Juv
    rw [E,ED,UV]
    field_simp [Q.1.ne',Q.2.1.ne']
    ring

/-- The actual metric derivative gives the printed three stress components,
including exact normalization (mixed perturbation counted twice). -/
theorem actual_shared_determinant_hilbert_stress (P : MatterPoint) (a b c : ℝ) :
    HasDerivAt (P.excess a b c)
      (-P.m/2*(P.Juu*a+P.Jvv*b+2*P.Juv*c)) 0 := by
  have hm := P.m_pos
  let f := fun t : ℝ=>(t*c-P.m⁻¹)^2-(t*a)*(t*b)
  let g := fun t : ℝ=>1+(t*a)*P.Yu^2+2*(t*c-P.m⁻¹)*P.Yu*P.Yv+(t*b)*P.Yv^2
  let A := fun t : ℝ=>t*a
  let B := fun t : ℝ=>t*b
  let C := fun t : ℝ=>t*c-P.m⁻¹
  have AD : HasDerivAt A a 0 := by simpa [A] using (hasDerivAt_id (0:ℝ)).mul_const a
  have BD : HasDerivAt B b 0 := by simpa [B] using (hasDerivAt_id (0:ℝ)).mul_const b
  have CD : HasDerivAt C c 0 := by simpa [C] using ((hasDerivAt_id (0:ℝ)).mul_const c).sub_const P.m⁻¹
  have FF : HasDerivAt f (2*(-P.m⁻¹)*c) 0 := by
    have H := (CD.pow 2).sub (AD.mul BD)
    change HasDerivAt f _ 0 at H
    simpa [A,B,C] using H
  have GG : HasDerivAt g (a*P.Yu^2+2*c*P.Yu*P.Yv+b*P.Yv^2) 0 := by
    have H := (((AD.mul_const (P.Yu^2)).const_add 1).add
      ((((CD.const_mul 2).mul_const P.Yu).mul_const P.Yv))).add (BD.mul_const (P.Yv^2))
    exact H
  have F0 : f 0 = (P.m⁻¹)^2 := by simp [f]
  have FR : Real.sqrt (f 0)=P.m⁻¹ := by rw [F0,Real.sqrt_sq (inv_nonneg.mpr P.m_pos.le)]
  have FP : 0<f 0 := by rw [F0]; positivity
  have FE : HasDerivAt (fun t=>(Real.sqrt (f t))⁻¹) (P.m^2*c) 0 := by
    have H := (FF.sqrt FP.ne').inv (FR.trans_ne (inv_ne_zero P.m_pos.ne'))
    rw [FR] at H
    convert H using 1
    field_simp [P.m_pos.ne']
  have G0 : g 0 = 1-2/P.m*P.Yu*P.Yv := by unfold g; ring
  have GR : Real.sqrt (g 0)=(1-P.p*P.q)/(1+P.p*P.q) := G0 ▸ P.loaded_root
  have Q := P.denoms
  have GP : g 0 ≠ 0 := by
    intro E
    rw [E,Real.sqrt_zero] at GR
    exact (div_pos Q.2.1 Q.1).ne' GR.symm
  have DG := (GG.sqrt GP).sub_const 1
  have J := (FE.mul DG).const_mul (-P.N)
  have L : (fun t=> -P.N*((Real.sqrt (f t))⁻¹*(Real.sqrt (g t)-1)))=P.excess a b c := by
    funext t
    unfold MatterPoint.excess f g
    ring
  change HasDerivAt (fun t=> -P.N*((Real.sqrt (f t))⁻¹*(Real.sqrt (g t)-1))) _ 0 at J
  rw [L] at J
  simp only [FR,inv_inv] at J
  let S := Real.sqrt (g 0)
  have S0 : S≠0 := by change Real.sqrt (g 0)≠0; rw [GR]; exact (div_pos Q.2.1 Q.1).ne'
  have ⟨A0,B0,C0⟩ := stress_from_invariant_root P S GR
  rw [A0,B0,C0]
  convert J using 1
  change _ = -P.N*(P.m^2*c*(S-1)+P.m*((a*P.Yu^2+2*c*P.Yu*P.Yv+b*P.Yv^2)/(2*S)))
  field_simp [S0]
  ring

theorem shared_mixed_nonnegative_and_support (P : MatterPoint) :
    0≤P.Juu ∧ 0≤P.Jvv ∧ 0≤P.Juv ∧
      (0<P.Juv ↔ 0<P.N ∧ P.p≠0 ∧ P.q≠0) := by
  have H := P.denoms.2.2
  have hm := P.m_pos
  have N := P.N_nonneg
  refine ⟨by unfold MatterPoint.Juu; positivity,by unfold MatterPoint.Jvv; positivity,
    by unfold MatterPoint.Juv; positivity,?_⟩
  constructor
  · intro S
    refine ⟨lt_of_le_of_ne N ?_,?_,?_⟩
    · intro E
      simp [MatterPoint.Juv,←E] at S
    · intro E
      simp [MatterPoint.Juv,E] at S
    · intro E
      simp [MatterPoint.Juv,E] at S
  · rintro ⟨N1,P1,Q1⟩
    unfold MatterPoint.Juv
    positivity

/-- On distinct ribbons each chiral member has its own determinant.
The sum of their genuine mixed stresses is zero, including overlap in base coordinates. -/
theorem split_ribbons_zero_mixed (P Q : MatterPoint) (PL : P.q=0) (QR : Q.p=0) :
    P.Juv+Q.Juv=0 := by simp [MatterPoint.Juv,PL,QR]

/-- Loaded-null chart first jets. The two null conditions are those of h+dY²,
and neither pulse is assumed to arrive as an independent axial beacon. -/
structure LoadedChartJet where
  m : ℝ
  N : ℝ
  uξ : ℝ
  uη : ℝ
  vξ : ℝ
  vη : ℝ
  fξ : ℝ
  gη : ℝ
  m_pos : 0<m
  N_nonneg : 0≤N
  uξ_pos : 0<uξ
  vη_pos : 0<vη
  nullξ : -2*m*uξ*vξ+fξ^2=0
  nullη : -2*m*uη*vη+gη^2=0
  branch : |(fξ/(Real.sqrt (2*m)*uξ))*(gη/(Real.sqrt (2*m)*vη))|<1

def LoadedChartJet.point (R : LoadedChartJet) : MatterPoint :=
  ⟨R.m,R.N,R.fξ/(Real.sqrt (2*R.m)*R.uξ),R.gη/(Real.sqrt (2*R.m)*R.vη),
    R.m_pos,R.N_nonneg,R.branch⟩
def LoadedChartJet.a (R : LoadedChartJet) : ℝ := R.fξ^2/2
def LoadedChartJet.b (R : LoadedChartJet) : ℝ := R.gη^2/2
def LoadedChartJet.Jac (R : LoadedChartJet) : ℝ := R.uξ*R.vη-R.uη*R.vξ

theorem loaded_axes_constraints_and_jacobian (R : LoadedChartJet) :
    R.vξ=R.a/(R.m*R.uξ) ∧ R.uη=R.b/(R.m*R.vη) ∧
    R.Jac=R.uξ*R.vη*R.point.D ∧ 0<R.Jac := by
  have hm := R.m_pos
  have hu := R.uξ_pos
  have hv := R.vη_pos
  have M : 0<Real.sqrt (2*R.m) := Real.sqrt_pos.2 (by positivity)
  have S : Real.sqrt (2*R.m)^2=2*R.m := Real.sq_sqrt (by positivity)
  have U : R.vξ=R.point.p^2*R.uξ := by
    unfold LoadedChartJet.point
    field_simp [M.ne',R.uξ_pos.ne']
    rw [S]
    nlinarith [R.nullξ]
  have V : R.uη=R.point.q^2*R.vη := by
    unfold LoadedChartJet.point
    field_simp [M.ne',R.vη_pos.ne']
    rw [S]
    nlinarith [R.nullη]
  have A : R.vξ=R.a/(R.m*R.uξ) := by
    unfold LoadedChartJet.a
    apply (eq_div_iff (by positivity : R.m*R.uξ≠0)).2
    nlinarith [R.nullξ]
  have B : R.uη=R.b/(R.m*R.vη) := by
    unfold LoadedChartJet.b
    apply (eq_div_iff (by positivity : R.m*R.vη≠0)).2
    nlinarith [R.nullη]
  have E : R.Jac=R.uξ*R.vη*R.point.D := by
    unfold LoadedChartJet.Jac MatterPoint.D
    rw [U,V]
    ring
  exact ⟨A,B,E,by rw [E]; exact mul_pos (mul_pos R.uξ_pos R.vη_pos) R.point.denoms.2.2⟩

#print axioms actual_shared_determinant_hilbert_stress
#print axioms shared_mixed_nonnegative_and_support
#print axioms split_ribbons_zero_mixed
#print axioms loaded_axes_constraints_and_jacobian
end
end SAQG.Sections.Gravity.Collision
