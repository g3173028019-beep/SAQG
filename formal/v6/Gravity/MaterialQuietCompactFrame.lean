import Gravity.MaterialQuietLabFrame

/-! Genuine quiet compact offset derivatives, including the four off-block
columns from the exact moving exponential, and their quadratic metric. -/
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false

def offFromOffsets (v : FieldOffsets) : M3 :=
  off ((v 5:ℂ)+(v 6:ℂ)*Complex.I) ((v 7:ℂ)+(v 8:ℂ)*Complex.I)

theorem literal_off_offset (q : MovingInput) : offOffset q=offFromOffsets q.2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [offOffset,offFromOffsets,offBasis1,offBasis2,offBasis3,offBasis4,off,
      Matrix.smul_apply,real_smul_matrix,map_add,map_mul,Complex.conj_I] <;> ring

theorem offFromOffsets_homogeneous (t : ℝ) (v : FieldOffsets) :
    offFromOffsets (t • v)=t • offFromOffsets v := by
  let z : MovingInput := (0,v)
  have h := literal_off_offset ((0,t • v):MovingInput)
  have h0 := literal_off_offset z
  rw [←h,←h0]
  unfold offOffset z
  simp only [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul]

private theorem offFromOffsets_off (v : FieldOffsets) : Off (offFromOffsets v) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [offFromOffsets,off,lower] at *

theorem offFromOffsets_quadratic (κ : ℝ) (v : FieldOffsets) :
    normSq κ (offFromOffsets v)=2*κ*((v 5)^2+(v 6)^2+(v 7)^2+(v 8)^2) := by
  unfold normSq offFromOffsets
  rw [off_pair]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    sub_zero,zero_add,mul_one,add_zero]
  ring

private theorem expAffine (X : M3) (a b : ℝ) :
    HasDerivAt (fun t => E X (a+b*t)) (b • (E X a*X)) 0 := by
  have he : (fun t : ℝ => E X (a+b*t)) = fun t => E X a * E (b • X) t := by
    funext t
    rw [E_add]
    have harg : E X (b*t) = E (b • X) t := by
      unfold E
      rw [smul_smul,mul_comm b t]
    rw [harg]
  rw [he]
  have H := (E_derivative (b • X) 0).const_mul (E X a)
  rw [E_zero,Matrix.one_mul,Matrix.mul_smul] at H
  exact H

private theorem rotate_product (A B C Ai Bi Ci dA dB dC : M3)
    (hA : Ai*A=1) (hB : Bi*B=1) (hC : C*Ci=1) :
    Bi*Ai*((dA*B+A*dB)*C+(A*B)*dC)*Ci =
      Bi*(Ai*dA)*B+Bi*dB+dC*Ci := by
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  have ht (X : M3) : Ai*(A*X)=X := by rw [← Matrix.mul_assoc,hA,Matrix.one_mul]
  have hq (X : M3) : Bi*(B*X)=X := by rw [← Matrix.mul_assoc,hB,Matrix.one_mul]
  simp only [hC,Matrix.mul_one,ht,hq]

def quietZc (p : ChartParameters) (q : Spacetime) : ℝ := centralSource p (q,0)
def quietZbar (p : ChartParameters) (q : Spacetime) : ℝ := axialSource p (q,0)

def quietBlockRate (p : ChartParameters) (q : Spacetime) (v : FieldOffsets) : M3 :=
  v 9 • T0 p.κ+
    EulerRight (p.k*quietZbar p q+0) p.θ (p.k*v 10+v 12) (v 11) (p.k*v 10-v 12)

/-- The angular background is held fixed, while *all eight* actual
compact source-offset columns vary through the original exponential and
Euler factors. This is its genuine body derivative after conjugating
only the static right block. -/
theorem actual_quiet_rotated_compact_offset (p : ChartParameters) (q : Spacetime)
    (v : FieldOffsets) :
    referenceRotatedLeft p.κ p.k (cy (q,0)) (quietZc p q) (quietZbar p q) p.θ 0
      (opVelocity (fun t => movingU p (quietOffsets q v t)) 0)=
    Ad (T0 p.κ) (offFromOffsets v) (-quietZc p q)+quietBlockRate p q v := by
  let y := cy (q,0)
  let Z₀ := quietZc p q
  let z₀ := quietZbar p q
  let g : ℝ→M3 := fun t => G ((p.k*z₀+0)+(p.k*v 10+v 12)*t)
    (p.θ+v 11*t) ((p.k*z₀-0)+(p.k*v 10-v 12)*t)
  let R := offFromOffsets v
  let L : ℝ→M3 := fun t => P0 y*E R t
  let Z : ℝ→M3 := fun t => E (T0 p.κ) (Z₀+v 9*t)
  have hfun : (fun t => movingU p (quietOffsets q v t)) = fun t => L t*Z t*g t := by
    funext t
    unfold movingU movingActualField quietOffsets L Z g E
    simp only [movingRegisteredCompact,Pi.smul_apply,smul_eq_mul,E]
    have hR : offOffset (q,t • v)=t • R := by
      rw [literal_off_offset,offFromOffsets_homogeneous]
    have hZ : centralSource p (q,t • v)=Z₀ := rfl
    have hz : axialSource p (q,t • v)=z₀ := rfl
    rw [hR,hZ,hz,mul_comm t (v 9),mul_comm t (v 10),mul_comm t (v 11),mul_comm t (v 12)]
    congr 2 <;> first | rfl | ring
  rw [hfun]
  have hg : DifferentiableAt ℝ g 0 := by
    exact (((expAffine t3 (p.k*z₀+0) (p.k*v 10+v 12)).fun_mul
      (expAffine t2 p.θ (v 11))).fun_mul
      (expAffine t3 (p.k*z₀-0) (p.k*v 10-v 12))).differentiableAt
  have hl := (E_derivative R 0).const_mul (P0 y)
  have hz := expAffine (T0 p.κ) Z₀ (v 9)
  have hD := ((hl.fun_mul hz).fun_mul hg.hasDerivAt).deriv
  change opVelocity (fun t => L t*Z t*g t) 0=
    ((P0 y*(E R 0*R))*Z 0+L 0*(v 9 • (E (T0 p.κ) Z₀*T0 p.κ)))*g 0+
      (L 0*Z 0)*opVelocity g 0 at hD
  have hl0 : L 0=P0 y := by simp [L,E_zero]
  have hz0 : Z 0=E (T0 p.κ) Z₀ := by simp [Z]
  have hg0 : g 0=G (p.k*z₀+0) p.θ (p.k*z₀-0) := by simp [g]
  rw [hl0,hz0,hg0,E_zero,Matrix.one_mul] at hD
  rw [hD]
  change E (T0 p.κ) (-Z₀)*P0Inverse y*_*GInv (p.k*z₀+0) p.θ (p.k*z₀-0)=_
  rw [rotate_product _ _ _ _ _ _ _ _ _ (actual_inverse y).1
    (E_cancel' _ _) (G_inverse _ _ _)]
  have hP : P0Inverse y*(P0 y*R)=R := by
    rw [← Matrix.mul_assoc,(actual_inverse y).1,Matrix.one_mul]
  have ht : E (T0 p.κ) (-Z₀)*(v 9 • (E (T0 p.κ) Z₀*T0 p.κ))=v 9 • T0 p.κ := by
    rw [Matrix.mul_smul,← Matrix.mul_assoc,E_cancel',Matrix.one_mul]
  rw [hP,ht]
  rw [show opVelocity g 0*GInv (p.k*z₀+0) p.θ (p.k*z₀-0)=_
    from actual_Euler_current (p.k*z₀+0) p.θ (p.k*z₀-0) (p.k*v 10+v 12) (v 11) (p.k*v 10-v 12)]
  change E (T0 p.κ) (-Z₀)*R*E (T0 p.κ) Z₀+v 9 • T0 p.κ+_=
    Ad (T0 p.κ) R (-Z₀)+quietBlockRate p q v
  rw [Ad,neg_neg]
  unfold quietBlockRate
  abel

private theorem quiet_compact_left_vs_rotated (p : ChartParameters) (q : Spacetime) (dU : M3) :
    normSq p.κ (movingInv p (q,0)*dU)=
      normSq p.κ (referenceRotatedLeft p.κ p.k (cy (q,0))
        (quietZc p q) (quietZbar p q) p.θ 0 dU) := by
  let y := cy (q,0)
  let Z₀ := quietZc p q
  let z₀ := quietZbar p q
  let G₀ := G (p.k*z₀+0) p.θ (p.k*z₀-0)
  let Cg := GInv (p.k*z₀+0) p.θ (p.k*z₀-0)
  have hc : Cg*G₀=1 := mul_eq_one_comm.mp (G_inverse _ _ _)
  have hgi : G₀*Cg=1 := G_inverse _ _ _
  have hR : offOffset (q,0)=0 := by simp [offOffset]
  have hL : movingInv p (q,0)=Cg*E (T0 p.κ) (-Z₀)*P0Inverse y := by
    unfold movingInv movingCompactInv
    rw [hR]
    simp [E,G₀,Cg,quietZc,quietZbar,Z₀,z₀,y,Matrix.mul_assoc]
  have hrot : G₀*(movingInv p (q,0)*dU)*Cg=
      referenceRotatedLeft p.κ p.k y Z₀ z₀ p.θ 0 dU := by
    rw [hL]
    unfold referenceRotatedLeft
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G₀ Cg,hgi,Matrix.one_mul]
  have h := pair_conjugation p.κ G₀ Cg (movingInv p (q,0)*dU) (movingInv p (q,0)*dU) hc
  rw [hrot] at h
  exact h.symm

private theorem off_conjugation_central (κ Z : ℝ) (X : M3) (h : Off X) :
    Off (Ad (T0 κ) X Z) := by
  unfold Ad T0
  rw [E_diagonal,E_diagonal]
  intro i j hij
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal,h i j hij]

private theorem quietBlockRate_block (p : ChartParameters) (q : Spacetime) (v : FieldOffsets) :
    Block (quietBlockRate p q v) := by
  intro i j h
  simp [quietBlockRate,Matrix.smul_apply,T0_block p.κ i j h,EulerRight_block _ _ _ _ _ i j h]

theorem actual_quiet_compact_offset_norm (p : ChartParameters) (q : Spacetime) (v : FieldOffsets)
    (hκ : 0<p.κ)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (q,0)) :
    normSq p.κ (targetVelocity (movingLaboratory p) (movingU p) (movingInv p)
      (offsetDirection v) (q,0)).2 =
    2*p.κ*((v 5)^2+(v 6)^2+(v 7)^2+(v 8)^2)+(v 9)^2+
      p.κ*p.k^2*(1+Real.cos p.θ)*(v 10)^2+(p.κ/2)*(v 11)^2+p.κ*(1-Real.cos p.θ)*(v 12)^2 := by
  have hd := h.compact.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quietOffsets_derivative q v) (by simp [quietOffsets])
  have hD : opVelocity (fun t => movingU p (quietOffsets q v t)) 0=
      fderiv ℝ (movingU p) (q,0) (offsetDirection v) := hd.deriv
  change normSq p.κ (movingInv p (q,0)*fderiv ℝ (movingU p) (q,0) (offsetDirection v))=_
  rw [←hD,quiet_compact_left_vs_rotated,actual_quiet_rotated_compact_offset]
  let R := offFromOffsets v
  let C := Ad (T0 p.κ) R (-quietZc p q)
  let B := quietBlockRate p q v
  have hCB : pair p.κ C B=0 := by
    unfold pair
    rw [trace_block_off C B (off_conjugation_central _ _ _ (offFromOffsets_off v))
      (quietBlockRate_block p q v)]
    simp
  have hBC := (pair_symm p.κ B C).trans hCB
  have hC : normSq p.κ C=
      2*p.κ*((v 5)^2+(v 6)^2+(v 7)^2+(v 8)^2) :=
    (pair_Ad p.κ (T0 p.κ) R R (-quietZc p q)).trans (offFromOffsets_quadratic p.κ v)
  have hB : normSq p.κ B=(v 9)^2+p.κ*p.k^2*(1+Real.cos p.θ)*(v 10)^2+
      (p.κ/2)*(v 11)^2+p.κ*(1-Real.cos p.θ)*(v 12)^2 := by
    have hb := compact_line_element p.κ p.k (cy (q,0)) (quietZbar p q) p.θ 0
      0 (v 9) (v 10) (v 11) (v 12) hκ
    simpa [compactCurrent,B,quietBlockRate] using hb
  have hsum : normSq p.κ (C+B)=normSq p.κ C+normSq p.κ B := by
    unfold normSq
    simp [pair_add_left,pair_add_right,hCB,hBC]
  change normSq p.κ (C+B)=_
  rw [hsum,hC,hB]
  ring

#print axioms actual_quiet_rotated_compact_offset
#print axioms actual_quiet_compact_offset_norm

end
end SAQG.Sections.Gravity.MaterialGramConnection

