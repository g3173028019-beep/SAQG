import Quantum.Section14MatrixNorm
import Quantum.Triplet
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exact derivatives of the noncommutative matrix exponential at an
actual diagonal matrix. The off-diagonal calculation uses actual
exponential conjugation, and coincident eigenvalues are handled by
the commuting summand. No guessed divided-difference derivative. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open NormedSpace Matrix
namespace SAQG.Quantum

variable {K : Type} [RCLike K]

abbrev Section14Mat (K : Type) := Matrix Triplet Triplet K

noncomputable def section14ExpFD (D : Section14Mat K) : Section14Mat K →L[K] Section14Mat K :=
  fderiv K (fun A : Section14Mat K => exp A) D

theorem section14ExpFD_valid (D : Section14Mat K) :
    HasFDerivAt (fun A : Section14Mat K => exp A) (section14ExpFD D) D :=
  (NormedSpace.exp_analytic (𝕂 := K) D).differentiableAt.hasFDerivAt

theorem section14ExpFD_commuting (D H : Section14Mat K) (h : Commute D H) :
    section14ExpFD D H = exp D*H := by
  have hL : HasDerivAt (fun t : K => D+t • H) H 0 := by
    have hL := ((hasDerivAt_id (0:K)).smul_const H).const_add D
    rw [one_smul] at hL
    exact hL
  have h1 : HasDerivAt (fun t : K => exp (D+t • H)) (section14ExpFD D H) 0 := by
    exact (section14ExpFD_valid (K := K) D).comp_hasDerivAt_of_eq 0 hL (by simp)
  have h2 : HasDerivAt (fun t : K => exp (D+t • H)) (exp D*H) 0 := by
    have hf (t : K) : exp (D+t • H) = exp D*exp (t • H) :=
      Matrix.exp_add_of_commute D (t • H) (h.smul_right t)
    have hExp : HasDerivAt (fun t : K => exp (t • H)) H 0 := by
      simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using hasDerivAt_exp_smul_const H (0:K)
    rw [funext hf]
    exact hExp.const_mul _
  exact h1.unique h2

theorem section14ExpFD_commutator (D L : Section14Mat K) :
    section14ExpFD D (L*D-D*L) = L*exp D-exp D*L := by
  let U (t : K) := exp (t • L)
  let V (t : K) := exp (t • (-L))
  have hU : HasDerivAt U L 0 := by
    simpa only [U,zero_smul,NormedSpace.exp_zero,one_mul] using hasDerivAt_exp_smul_const L (0:K)
  have hV : HasDerivAt V (-L) 0 := by
    simpa only [V,zero_smul,NormedSpace.exp_zero,one_mul] using hasDerivAt_exp_smul_const (-L) (0:K)
  have hIn : HasDerivAt (fun t => U t*D*V t) (L*D-D*L) 0 := by
    have h := (hU.mul_const D).fun_mul hV
    simpa only [U,V,zero_smul,NormedSpace.exp_zero,one_mul,mul_one,mul_neg,sub_eq_add_neg] using h
  have hOut : HasDerivAt (fun t => U t*exp D*V t) (L*exp D-exp D*L) 0 := by
    have h := (hU.mul_const (exp D)).fun_mul hV
    simpa only [U,V,zero_smul,NormedSpace.exp_zero,one_mul,mul_one,mul_neg,sub_eq_add_neg] using h
  have hCompose : HasDerivAt (fun t => exp (U t*D*V t))
      (section14ExpFD D (L*D-D*L)) 0 := by
    exact (section14ExpFD_valid (K := K) D).comp_hasDerivAt_of_eq 0 hIn (by simp [U,V])
  have hFormula (t : K) : exp (U t*D*V t) = U t*exp D*V t := by
    have hInv : V t = (U t)⁻¹ := by
      simp only [U,V,smul_neg]
      exact Matrix.exp_neg _
    rw [hInv]
    exact Matrix.exp_conj _ _ (Matrix.isUnit_exp _)
  rw [funext hFormula] at hCompose
  exact hCompose.unique hOut

noncomputable def section14ExpDivDiff (x y : K) : K :=
  if x=y then exp x else (exp x-exp y)/(x-y)

theorem section14ExpFD_diagonal (d : Triplet → K) (H : Section14Mat K) (i j : Triplet) :
    section14ExpFD (diagonal d) H i j = section14ExpDivDiff (d i) (d j)*H i j := by
  classical
  let D : Section14Mat K := diagonal d
  let H₀ : Section14Mat K := fun i j => if d i=d j then H i j else 0
  let L : Section14Mat K := fun i j => if d i=d j then 0 else H i j/(d j-d i)
  have hc : Commute D H₀ := by
    ext i j
    change (D*H₀) i j = (H₀*D) i j
    simp only [D,Matrix.diagonal_mul,Matrix.mul_diagonal,H₀]
    by_cases h : d i = d j
    · simp [h,mul_comm]
    · simp [h]
  have hSplit : H = H₀+(L*D-D*L) := by
    ext p q
    simp only [D,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.add_apply,Matrix.sub_apply,H₀,L]
    by_cases h : d p = d q
    · simp [h]
    · simp only [h,if_false,zero_add]
      field_simp [sub_ne_zero.mpr (Ne.symm h)] <;> ring
  change section14ExpFD D H i j = _
  conv_lhs => rw [hSplit,map_add,section14ExpFD_commuting D H₀ hc,section14ExpFD_commutator D L]
  have hDexp : exp D = diagonal (fun i => exp (d i)) := by
    change exp (diagonal d) = _
    exact (Matrix.exp_diagonal d).trans (congrArg Matrix.diagonal (Pi.exp_def d))
  simp only [hDexp,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.add_apply,Matrix.sub_apply,H₀,L,section14ExpDivDiff]
  by_cases h : d i = d j
  · simp [h]
  · simp only [h,if_false,mul_zero,zero_add]
    field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr (Ne.symm h)] <;> ring

theorem section14Exp_actualDiagonalLine (d : Triplet → K) (H : Section14Mat K) (i j : Triplet) :
    HasDerivAt (fun t : K => (exp (diagonal d+t • H)) i j)
      (section14ExpDivDiff (d i) (d j)*H i j) 0 := by
  let E := (Matrix.entryLinearMap K K i j).toContinuousLinearMap
  have hL : HasDerivAt (fun t : K => diagonal d+t • H) H 0 := by
    have hp := ((hasDerivAt_id (0:K)).smul_const H).const_add (diagonal d)
    rw [one_smul] at hp
    exact hp
  have hD := (section14ExpFD_valid (K := K) (diagonal d)).comp_hasDerivAt_of_eq 0 hL (by simp)
  have hw := E.hasFDerivAt.comp_hasDerivAt (0:K) hD
  change HasDerivAt (fun t : K => (exp (diagonal d+t • H)) i j)
    (section14ExpFD (diagonal d) H i j) 0 at hw
  rwa [section14ExpFD_diagonal] at hw

#print axioms section14ExpFD_commuting
#print axioms section14ExpFD_commutator
#print axioms section14ExpFD_diagonal
#print axioms section14Exp_actualDiagonalLine
end SAQG.Quantum
