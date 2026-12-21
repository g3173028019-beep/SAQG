import Quantum.RotatingLocalMass
import Quantum.InertiaIntegrals

/-! §5.6 org:extra. The signed octet and its derivative are retained
in their actual frame; only the Feynman denominators are degenerate. -/
noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Matrix Interval Topology
namespace SAQG.Quantum.Section05
open SAQG.Quantum.RotatingLocalMass
set_option maxHeartbeats 1200000

abbrev OctMat := Matrix Copy Copy ℝ

def isolatedSignedMass (m a b x : ℝ) : OctMat :=
  m • G0+Gr (Real.sqrt x) a b

def isolatedSignedDot (x : ℝ) : OctMat :=
  sqrtSlope x • Gr 1 0 0

def isolatedSquaredGap (m a b x : ℝ) : ℝ := m^2+x+a^2+b^2

private theorem Gr1_sq : (Gr (1:ℝ) 0 0)^2=(1:OctMat) := by
  rw [Gr_sq]
  simp [signedNormSq]

private theorem Gr_a_b_anticommute (a b : ℝ) :
    Gr 0 a b * Gr (1:ℝ) 0 0+Gr 1 0 0*Gr 0 a b=0 := by
  have H := Gr_sq (1:ℝ) a b
  rw [Gr_affine 1 a b,one_smul,pow_two,add_mul,mul_add,mul_add,
    ← pow_two (Gr 0 a b),← pow_two (Gr 1 0 0),Gr_sq 0 a b,Gr1_sq] at H
  have Z : signedNormSq (1:ℝ) a b=signedNormSq 0 a b+1 := by
    unfold signedNormSq
    ring
  rw [Z,add_smul,one_smul] at H
  have J : Gr 0 a b * Gr (1:ℝ) 0 0+Gr 1 0 0*Gr 0 a b +
      (signedNormSq (0:ℝ) a b • (1:OctMat)+1) =
    0+(signedNormSq (0:ℝ) a b • (1:OctMat)+1) := by
    convert H using 1 <;> abel
  exact add_right_cancel J

theorem actual_isolated_mass_square (m a b x : ℝ) (hx : 0≤x) :
    (isolatedSignedMass m a b x)^2=isolatedSquaredGap m a b x • (1:OctMat) := by
  have Hc : (G0:OctMat)*Gr (Real.sqrt x) a b+Gr (Real.sqrt x) a b*G0=0 := by
    rw [G0_Gr_anticommute,neg_add_cancel]
  unfold isolatedSignedMass
  calc
    _ = m^2 • ((G0:OctMat)^2) +
        m • (G0*Gr (Real.sqrt x) a b+Gr (Real.sqrt x) a b*G0) +
        (Gr (Real.sqrt x) a b)^2 := by
      simp only [pow_two,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,smul_add]
      abel
    _ = _ := by
      rw [G0_sq,Hc,smul_zero,add_zero,Gr_sq,← add_smul]
      congr 1
      unfold isolatedSquaredGap signedNormSq
      rw [Real.sq_sqrt hx]
      ring

theorem actual_isolated_signed_dot_square (x : ℝ) (hx : 0<x) :
    (isolatedSignedDot x)^2=(1/(4*x)) • (1:OctMat) := by
  unfold isolatedSignedDot
  rw [pow_two,smul_mul_assoc,mul_smul_comm,smul_smul,← pow_two (Gr _ _ _),Gr1_sq]
  congr 1
  unfold sqrtSlope
  rw [← pow_two]
  have H := Real.sq_sqrt hx.le
  field_simp [(Real.sqrt_pos.2 hx).ne',hx.ne']
  nlinarith only [H]

theorem actual_isolated_square_dot_is_one (m a b x : ℝ) (hx : 0<x) :
    isolatedSignedMass m a b x*isolatedSignedDot x+
      isolatedSignedDot x*isolatedSignedMass m a b x = (1:OctMat) := by
  let A : OctMat := m • G0+Gr 0 a b
  let G : OctMat := Gr 1 0 0
  have H : A*G+G*A=0 := by
    unfold A G
    rw [add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
    calc
      _ = m • (G0*Gr (1:ℝ) 0 0+Gr 1 0 0*G0)+(Gr 0 a b*Gr 1 0 0+Gr 1 0 0*Gr 0 a b) := by
        rw [smul_add]
        abel
      _ = 0 := by rw [G0_Gr_anticommute,neg_add_cancel,Gr_a_b_anticommute,smul_zero,zero_add]
  have Hs : G*G=1 := by simpa only [G,pow_two] using Gr1_sq
  have Hd : isolatedSignedMass m a b x=A+Real.sqrt x • G := by
    unfold isolatedSignedMass A G
    rw [Gr_affine]
    abel
  rw [Hd,isolatedSignedDot]
  change (A+Real.sqrt x • G)*(sqrtSlope x • G)+(sqrtSlope x • G)*(A+Real.sqrt x • G)=_
  rw [mul_smul_comm,smul_mul_assoc,← smul_add,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,Hs]
  have E : (A*G+Real.sqrt x • (1:OctMat))+(G*A+Real.sqrt x • 1)=
    (A*G+G*A)+(Real.sqrt x+Real.sqrt x) • 1 := by rw [add_smul]; abel
  rw [E,H,zero_add,smul_smul]
  have E' : sqrtSlope x*(Real.sqrt x+Real.sqrt x)=1 := by
    unfold sqrtSlope
    field_simp [(Real.sqrt_pos.2 hx).ne']
    ring
  rw [E',one_smul]

private theorem transpose_Gr_local (r a b : ℝ) : (Gr r a b)ᵀ=Gr r a b := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;> simp [Gr,qblock]

private theorem normalize_frame_sums (D A U : OctMat) (d : Copy→ℝ) (z a₂ : ℝ)
    (hU : Uᵀ*U=1) (hU' : U*Uᵀ=1) (hd : Uᵀ*D*U=diagonal d)
    (hA : Aᵀ=A) (hD2 : D^2=z • (1:OctMat)) (hA2 : A^2=a₂ • (1:OctMat))
    (hL : D*A+A*D=1) :
    let F := Uᵀ*A*U
    (∀ i,d i^2=z) ∧
      (∑ i : Copy, ∑ j : Copy,(F i j)^2)=8*a₂ ∧
      (∑ i : Copy, ∑ j : Copy,((d i+d j)*F i j)^2)=8 := by
  intro F
  have step (B C : OctMat) : (Uᵀ*B*U)*(Uᵀ*C*U)=Uᵀ*(B*C)*U := by
    calc
      _ = Uᵀ*B*(U*Uᵀ)*C*U := by noncomm_ring
      _ = _ := by rw [hU',Matrix.mul_one,Matrix.mul_assoc Uᵀ B C]
  have sc (c : ℝ) : Uᵀ*(c • (1:OctMat))*U=c • (1:OctMat) := by
    rw [mul_smul_comm,Matrix.mul_one,smul_mul_assoc,hU]
  have HD : diagonal d * diagonal d=z • (1:OctMat) := by
    rw [← hd,step,← pow_two D,hD2,sc]
  have HA : F*F=a₂ • (1:OctMat) := by
    dsimp only [F]
    rw [step,← pow_two A,hA2,sc]
  have HT : Fᵀ=F := by
    dsimp only [F]
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hA,Matrix.mul_assoc]
  have HL : diagonal d * F+F*diagonal d=1 := by
    dsimp only [F]
    rw [← hd,step,step,← Matrix.add_mul,← Matrix.mul_add,hL,Matrix.mul_one,hU]
  have Hentry (i j : Copy) : (d i+d j)*F i j=(1:OctMat) i j := by
    have E := congrArg (fun Z : OctMat=>Z i j) HL
    simpa only [Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,add_mul,mul_comm (d j)] using E
  have eight : (1:OctMat).trace=8 := by simp [Copy,Half,Matrix.trace_one]
  refine ⟨?_,?_,?_⟩
  · intro i
    have E := congrArg (fun Z : OctMat=>Z i i) HD
    simpa [Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply,pow_two] using E
  · have EQ : (∑ i : Copy,∑ j : Copy,(F i j)^2)=(F*F).trace := by
      unfold Matrix.trace
      apply Finset.sum_congr rfl
      intro i _
      change _=∑ j,F i j*F j i
      apply Finset.sum_congr rfl
      intro j _
      have J := congrArg (fun Z : OctMat=>Z i j) HT
      change F j i=F i j at J
      rw [J,pow_two]
    rw [EQ,HA,Matrix.trace_smul,eight,smul_eq_mul,mul_comm]
  · simp_rw [Hentry,Matrix.one_apply]
    simp [Copy,Half]

private theorem integrate_u_one_sub_exact :
    (∫ u : ℝ in 0..1,u*(1-u))=1/6 := by
  have E : (fun u : ℝ=>u*(1-u))=fun u=>u-u^2 := by funext u; ring
  have A : IntervalIntegrable (fun u : ℝ=>u) volume 0 1 := continuous_id.intervalIntegrable _ _
  have B : IntervalIntegrable (fun u : ℝ=>u^2) volume 0 1 := (continuous_id.pow _).intervalIntegrable _ _
  rw [E,intervalIntegral.integral_sub A B,integral_id,integral_pow]
  norm_num

private theorem equal_square_majorana_integral (d e A z : ℝ) (hd : d^2=z) (he : e^2=z)
    (hz : 0<z) :
    (∫ u : ℝ in 0..1,majoranaInertiaKernel d e A u)=A^2/z-((d+e)*A)^2/(6*z^2) := by
  have E : (fun u : ℝ=>majoranaInertiaKernel d e A u) =
      fun u=>A^2/z-(((d+e)*A)^2/z^2)*(u*(1-u)) := by
    funext u
    unfold majoranaInertiaKernel
    rw [← majorana_square_identity]
    have Z : massInterpolation d e u=z := by unfold massInterpolation; rw [hd,he]; ring
    rw [Z]
    field_simp [hz.ne']
  have C : IntervalIntegrable (fun _ : ℝ=>A^2/z) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have F : IntervalIntegrable (fun u : ℝ=>(((d+e)*A)^2/z^2)*(u*(1-u))) volume 0 1 := by
    exact (show Continuous (fun u : ℝ=>(((d+e)*A)^2/z^2)*(u*(1-u))) by fun_prop).intervalIntegrable _ _
  rw [E,intervalIntegral.integral_sub C F,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,integrate_u_one_sub_exact]
  ring

/-- Eq. org:extra from the actual octet. U is any orthogonal signed
eigenframe and the degeneracy is proved from the native squared mass. -/
theorem actual_isolated_signed_majorana_inertia (m a b x hbar : ℝ) (hx : 0<x)
    (U : OctMat) (d : Copy→ℝ) (hU : Uᵀ*U=1) (hU' : U*Uᵀ=1)
    (hd : Uᵀ*isolatedSignedMass m a b x*U=diagonal d) :
    let z := isolatedSquaredGap m a b x
    let A := Uᵀ*isolatedSignedDot x*U
    hbar/(8*Real.pi)*((∑ i : Copy,∑ j : Copy,
      ∫ u : ℝ in 0..1,majoranaInertiaKernel (d i) (d j) (A i j) u)/8) =
      hbar/(96*Real.pi*z^2)+hbar/(32*Real.pi*z)*(1/x-1/z) := by
  intro z A
  have hz : 0<z := by unfold z isolatedSquaredGap; positivity
  have symmA : (isolatedSignedDot x)ᵀ=isolatedSignedDot x := by
    unfold isolatedSignedDot
    rw [Matrix.transpose_smul,transpose_Gr_local]
  have H := normalize_frame_sums (isolatedSignedMass m a b x) (isolatedSignedDot x) U d z
    (1/(4*x)) hU hU' hd symmA (actual_isolated_mass_square m a b x hx.le)
    (actual_isolated_signed_dot_square x hx) (actual_isolated_square_dot_is_one m a b x hx)
  obtain ⟨D,B,C⟩ := H
  have B' : (∑ i : Copy,∑ j : Copy,(A i j)^2)=8*(1/(4*x)) := B
  have C' : (∑ i : Copy,∑ j : Copy,((d i+d j)*A i j)^2)=8 := C
  simp_rw [equal_square_majorana_integral _ _ _ z (D _) (D _) hz,Finset.sum_sub_distrib,
    ← Finset.sum_div]
  rw [B',C']
  field_simp [hx.ne',hz.ne',Real.pi_ne_zero]
  ring

#print axioms actual_isolated_mass_square
#print axioms actual_isolated_signed_dot_square
#print axioms actual_isolated_square_dot_is_one
#print axioms actual_isolated_signed_majorana_inertia
end SAQG.Quantum.Section05
