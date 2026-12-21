import Mathlib.Analysis.Matrix.Normed
import Quantum.SupportBridge
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Source org:mass/org:inertia: the actual signed, non-isospectral
positive squared-load coordinate and its local first and second variations. -/
open Matrix Filter
open scoped BigOperators Matrix Kronecker Topology Matrix.Norms.Elementwise
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
namespace SAQG.Quantum.RotatingLocalMass

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance (priority := 2000) matrixTopology {m n : Type*} [Fintype m] [Fintype n] :
    TopologicalSpace (Matrix m n ℝ) :=
  (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix m n ℝ)).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance (priority := 2000) matrixAddGroup {m n : Type*} [Fintype m] [Fintype n] :
    AddCommGroup (Matrix m n ℝ) :=
  (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix m n ℝ)).toAddCommGroup

local instance (priority := 2000) matrixRealModule {m n : Type*} [Fintype m] [Fintype n] :
    Module ℝ (Matrix m n ℝ) :=
  (Matrix.normedSpace : NormedSpace ℝ (Matrix m n ℝ)).toModule

def loadDirection (e : ι → ℝ) : Matrix (ι × Copy) (ι × Copy) ℝ :=
  vecMulVec e e ⊗ₖ Gr (1:ℝ) 0 0

def bodyDirection (e : ι → ℝ) : Matrix (ι × Copy) (ι × Copy) ℝ :=
  vecMulVec e e ⊗ₖ (1 : Matrix Copy Copy ℝ)

def commutatorDirection (H : Matrix ι ι ℝ) (e : ι → ℝ) :
    Matrix (ι × Copy) (ι × Copy) ℝ :=
  (H*vecMulVec e e-vecMulVec e e*H) ⊗ₖ (G0*Gr (1:ℝ) 0 0)

def loadMass (H : Matrix ι ι ℝ) (e : ι → ℝ) (a b x : ℝ) :
    Matrix (ι × Copy) (ι × Copy) ℝ := tensorMass H e (Real.sqrt x) a b

def sqrtSlope (x : ℝ) : ℝ := 1/(2*Real.sqrt x)

def sqrtCurvature (x : ℝ) : ℝ := -1/(4*(Real.sqrt x)^3)

theorem sqrtSlope_hasDeriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt sqrtSlope (sqrtCurvature x) x := by
  have hn := (Real.sqrt_pos.2 hx).ne'
  have hs := (hasDerivAt_const x (1:ℝ)).div ((Real.hasDerivAt_sqrt hx.ne').const_mul 2)
    (mul_ne_zero (by norm_num) hn)
  have ht : HasDerivAt (fun t : ℝ => 1/(2*Real.sqrt t))
      (-1/(4*(Real.sqrt x)^3)) x := by
    convert hs using 1
    field_simp [hn]
    ring
  exact ht

theorem Gr_affine (r a b : ℝ) :
    Gr r a b = Gr 0 a b + r • Gr 1 0 0 := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;> simp [Gr,qblock]

omit [Fintype ι] [DecidableEq ι] in
theorem loadMass_affine (H : Matrix ι ι ℝ) (e : ι → ℝ) (a b x : ℝ) :
    loadMass H e a b x = tensorMass H e 0 a b + Real.sqrt x • loadDirection e := by
  unfold loadMass tensorMass loadDirection
  rw [Gr_affine, Matrix.kronecker_add, Matrix.kronecker_smul]
  abel

omit [DecidableEq ι] in
theorem loadMass_hasDeriv (H : Matrix ι ι ℝ) (e : ι → ℝ) (a b x : ℝ) (hx : 0 < x) :
    HasDerivAt (loadMass H e a b) (sqrtSlope x • loadDirection e) x := by
  have hs := ((Real.hasDerivAt_sqrt hx.ne').smul_const
    (loadDirection e)).const_add (tensorMass H e 0 a b)
  have hfun : loadMass H e a b =
      fun u => tensorMass H e 0 a b + Real.sqrt u • loadDirection e := funext (loadMass_affine H e a b)
  rw [hfun]
  exact hs

omit [DecidableEq ι] in
theorem loadMass_second (H : Matrix ι ι ℝ) (e : ι → ℝ) (a b x : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv (loadMass H e a b)) (sqrtCurvature x • loadDirection e) x := by
  apply ((sqrtSlope_hasDeriv x hx).smul_const (loadDirection e)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (loadMass_hasDeriv H e a b y hy).deriv

/-- The local square used by the scalar sector and by the spin-square
sector of the parity-even Majorana operator. -/
def localSquare (H : Matrix ι ι ℝ) (e : ι → ℝ) (a b x : ℝ) :
    Matrix (ι × Copy) (ι × Copy) ℝ := (loadMass H e a b x)^2

theorem localSquare_affine (H : Matrix ι ι ℝ) (e : ι → ℝ)
    (he : ∑ i, e i^2 = 1) (a b x : ℝ) (hx : 0 ≤ x) :
    localSquare H e a b x = localSquare H e a b 0 +
      x • bodyDirection e + Real.sqrt x • commutatorDirection H e := by
  simp only [localSquare,loadMass,Real.sqrt_zero,tensorMass_square H e he]
  rw [Gr_affine,Matrix.mul_add,Matrix.mul_smul,Matrix.kronecker_add,Matrix.kronecker_smul]
  have hn : signedNormSq (Real.sqrt x) a b = signedNormSq 0 a b+x := by
    simp [signedNormSq,Real.sq_sqrt hx]
    ring
  rw [hn,add_smul,← add_assoc (H^2),Matrix.add_kronecker,Matrix.smul_kronecker]
  unfold bodyDirection commutatorDirection
  abel

theorem localSquare_hasDeriv (H : Matrix ι ι ℝ) (e : ι → ℝ)
    (he : ∑ i, e i^2 = 1) (a b x : ℝ) (hx : 0 < x) :
    HasDerivAt (localSquare H e a b)
      (bodyDirection e+sqrtSlope x • commutatorDirection H e) x := by
  have hL : HasDerivAt (fun u => localSquare H e a b 0+u • bodyDirection e)
      (bodyDirection e) x := by
    have h := ((hasDerivAt_id x).smul_const (bodyDirection e)).const_add (localSquare H e a b 0)
    rw [one_smul] at h
    exact h
  have hR : HasDerivAt (fun u => Real.sqrt u • commutatorDirection H e)
      (sqrtSlope x • commutatorDirection H e) x :=
    (Real.hasDerivAt_sqrt hx.ne').smul_const (commutatorDirection H e)
  apply (hL.fun_add hR).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with u hu
  exact localSquare_affine H e he a b u hu.le

theorem localSquare_second (H : Matrix ι ι ℝ) (e : ι → ℝ)
    (he : ∑ i, e i^2 = 1) (a b x : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv (localSquare H e a b))
      (sqrtCurvature x • commutatorDirection H e) x := by
  apply (((sqrtSlope_hasDeriv x hx).smul_const
    (commutatorDirection H e)).const_add (bodyDirection e)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (localSquare_hasDeriv H e he a b y hy).deriv

/-- In the rigid/commuting support, the bosonic contact curvature in
the squared coordinate is zero; the signed mass curvature above need
not vanish. -/
theorem localSquare_second_commuting (H : Matrix ι ι ℝ) (e : ι → ℝ)
    (he : ∑ i, e i^2 = 1) (a b x : ℝ) (hx : 0 < x)
    (hc : Commute H (vecMulVec e e)) :
    HasDerivAt (deriv (localSquare H e a b)) 0 x := by
  have hz : commutatorDirection H e = 0 := by
    unfold commutatorDirection
    rw [hc.eq,sub_self,Matrix.zero_kronecker]
  simpa [hz] using localSquare_second H e he a b x hx

#print axioms loadMass_second
#print axioms localSquare_second
#print axioms localSquare_second_commuting
end SAQG.Quantum.RotatingLocalMass
