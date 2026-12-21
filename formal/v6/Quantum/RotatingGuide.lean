import Dynamics.Analytic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Rotating guide response, manuscript `org:inertia`.
Finite real scalar and two-spinor Fourier regulators and their parity-even
relative determinant are kept distinct from the continuum pair integral. -/

open Matrix Complex Filter MeasureTheory Set
open scoped BigOperators Matrix Topology Interval
noncomputable section
set_option maxHeartbeats 1200000
namespace SAQG.Quantum.RotatingGuide
open SAQG.Full.Dynamics

section Hessian
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real parity-even relative log determinant for an affine, Hermitian
insertion in a finite normalized Euclidean quadratic form. -/
def relLogDet (B : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  Real.log ((1+(Complex.ofReal t) • B).det.re)

private theorem affine_det (B : Matrix ι ι ℂ) (hB : B.IsHermitian) (t : ℝ) :
    (1+(Complex.ofReal t) • B).det.re = ∏ i, (1+t*hB.eigenvalues i) := by
  let U := hB.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal (fun i => (hB.eigenvalues i : ℂ))
  let aut := Unitary.conjStarAlgAut ℂ _ U
  have he : B = aut D := hB.spectral_theorem
  have hdiag : 1+(Complex.ofReal t) • D =
      diagonal (fun i => (Complex.ofReal (1+t*hB.eigenvalues i))) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul,Matrix.diagonal_add]
    congr 1
    funext i
    simp [Complex.ofReal_add,Complex.ofReal_mul]
  have ha : 1+(Complex.ofReal t) • B = aut (1+(Complex.ofReal t) • D) := by
    rw [map_add,map_one,map_smul,← he]
  rw [ha,hdiag]
  have hdet (X : Matrix ι ι ℂ) : (aut X).det = X.det := by
    change ((U : Matrix ι ι ℂ) * X * star (U : Matrix ι ι ℂ)).det = X.det
    rw [Matrix.det_mul_comm,← Matrix.mul_assoc (star (U : Matrix ι ι ℂ)),
      Unitary.coe_star_mul_self,Matrix.one_mul]
  rw [hdet,Matrix.det_diagonal,← Complex.ofReal_prod,Complex.ofReal_re]

private theorem affine_factors_pos (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < 1+t*hB.eigenvalues i := by
  rw [Filter.eventually_all]
  intro i
  have hc : Continuous (fun t : ℝ => 1+t*hB.eigenvalues i) := by fun_prop
  apply hc.continuousAt.eventually
  exact (lt_mem_nhds (by simp) : Ioi (0:ℝ) ∈ 𝓝 (1+(0:ℝ)*hB.eigenvalues i))

private theorem relLogDet_eq_leadingSpectrum (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    relLogDet B =ᶠ[𝓝 0] fun t => ∑ i, Real.log (1+t*hB.eigenvalues i) := by
  filter_upwards [affine_factors_pos B hB] with t ht
  rw [relLogDet,affine_det B hB]
  exact Real.log_prod fun i _ => (ht i).ne'

private theorem deriv_relLogDet_eq (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    deriv (relLogDet B) =ᶠ[𝓝 0] fun t => ∑ i, hB.eigenvalues i/(1+t*hB.eigenvalues i) := by
  have hE := (relLogDet_eq_leadingSpectrum B hB).eventuallyEq_nhds
  filter_upwards [affine_factors_pos B hB,hE] with t ht he
  have d : HasDerivAt (fun x : ℝ => ∑ i, Real.log (1+x*hB.eigenvalues i))
    (∑ i, hB.eigenvalues i/(1+t*hB.eigenvalues i)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa [mul_comm] using (((hasDerivAt_id t).mul_const
      (hB.eigenvalues i)).const_add 1).log (ht i).ne'
  exact (d.congr_of_eventuallyEq he).deriv

theorem relLogDet_second_eigen (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    HasDerivAt (deriv (relLogDet B)) (-∑ i, (hB.eigenvalues i)^2) 0 := by
  have H : HasDerivAt (fun t : ℝ => ∑ i, hB.eigenvalues i/(1+t*hB.eigenvalues i))
    (∑ i, -(hB.eigenvalues i)^2) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have h := (hasDerivAt_const (0:ℝ) (hB.eigenvalues i)).div
      (((hasDerivAt_id (0:ℝ)).mul_const (hB.eigenvalues i)).const_add 1) (by simp)
    convert h using 1
    · rfl
    · simp [sq]
  rw [← Finset.sum_neg_distrib]
  exact H.congr_of_eventuallyEq (deriv_relLogDet_eq B hB)

theorem square_trace_eigen (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    (B*B).trace.re = ∑ i, (hB.eigenvalues i)^2 := by
  let U := hB.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal (fun i => (hB.eigenvalues i : ℂ))
  let aut := Unitary.conjStarAlgAut ℂ _ U
  have he : B = aut D := hB.spectral_theorem
  conv_lhs => rw [he,← map_mul]
  change ((U : Matrix ι ι ℂ) * (D*D) * star (U : Matrix ι ι ℂ)).trace.re = _
  rw [Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul]
  simp [D,Matrix.diagonal_mul_diagonal,Complex.re_sum,Complex.mul_re,sq]

/-- Genuine second derivative of the actual finite determinant, not a
trace coefficient introduced as a premise. -/
theorem relLogDet_second (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    HasDerivAt (deriv (relLogDet B)) (-(B*B).trace.re) 0 := by
  rw [square_trace_eigen B hB]
  exact relLogDet_second_eigen B hB
end Hessian

/-- With delta q pointing from the source Fourier mode to the target,
the derivative insertion is −i gamma·delta q. The two gamma matrices
are the real Euclidean Pauli matrices sigma3 and sigma1. -/
def spinInsertion (l p q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(l:ℂ)-I*(p:ℂ), -I*(q:ℂ); -I*(q:ℂ), (l:ℂ)+I*(p:ℂ)]

theorem spinInsertion_adjoint (l p q : ℝ) :
    (spinInsertion l p q)ᴴ = spinInsertion l (-p) (-q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinInsertion,Complex.conj_I]

/-- Actual spin trace: mixed scalar/one-gamma terms cancel, and two
derivative insertions have the positive Euclidean momentum square. -/
theorem spin_trace (l p q : ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      spinInsertion l p q i j * spinInsertion l (-p) (-q) j i) =
      (Complex.ofReal (2*(l^2+p^2+q^2))) := by
  simp [spinInsertion,Fin.sum_univ_two,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]
  linear_combination (-2*(p:ℂ)^2-2*(q:ℂ)^2)*Complex.I_sq

section Operator
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

abbrev Mode (κ ι : Type*) := κ × ι

def freeInv (k : κ → ℝ×ℝ) (d : ι → ℝ) (x : Mode κ ι) : ℝ :=
  (magSq (k x.1)+(d x.2)^2)⁻¹

/-- The actual matrix derivative of the square of a signed mass matrix. -/
theorem mass_square_first (d : ι → ℝ) (A : Matrix ι ι ℝ) (i j : ι) :
    (Matrix.diagonal d * A + A * Matrix.diagonal d) i j = (d i+d j)*A i j := by
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

def scalarV (d : ι → ℝ) (A : Matrix ι ι ℝ) (η : Matrix κ κ ℂ)
    : Matrix (Mode κ ι) (Mode κ ι) ℂ := fun x y =>
  η x.1 y.1 * ((A x.2 y.2 : ℝ):ℂ) * ((d x.2+d y.2 : ℝ):ℂ)

def majoranaV (k : κ → ℝ×ℝ) (d : ι → ℝ) (A : Matrix ι ι ℝ) (η : Matrix κ κ ℂ)
    : Matrix (Mode κ ι × Fin 2) (Mode κ ι × Fin 2) ℂ := fun x y =>
  η x.1.1 y.1.1 * ((A x.1.2 y.1.2 : ℝ):ℂ) *
    spinInsertion (d x.1.2+d y.1.2) ((k x.1.1).1-(k y.1.1).1)
      ((k x.1.1).2-(k y.1.1).2) x.2 y.2

def normalizeV {J : Type*} (g : J → ℝ) (V : Matrix J J ℂ) : Matrix J J ℂ :=
  fun x y => ((Real.sqrt (g x):ℝ):ℂ) * V x y * ((Real.sqrt (g y):ℝ):ℂ)

theorem normalization_hermitian {J : Type*} (g : J → ℝ) (V : Matrix J J ℂ)
    (h : V.IsHermitian) : (normalizeV g V).IsHermitian := by
  ext x y
  have e := congrFun (congrFun h.eq x) y
  change (starRingEnd ℂ) (V y x) = V x y at e
  change (starRingEnd ℂ) (normalizeV g V y x) = normalizeV g V x y
  simp only [normalizeV, map_mul, Complex.conj_ofReal]
  rw [e]
  ring

theorem normalization_trace {J : Type*} [Fintype J]
    (g : J → ℝ) (hg : ∀ x, 0 ≤ g x) (V : Matrix J J ℂ) :
    (normalizeV g V * normalizeV g V).trace =
      ∑ x, ∑ y, (g x : ℂ)*(g y : ℂ)*V x y*V y x := by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have hx : ((Real.sqrt (g x):ℝ):ℂ)^2 = (g x:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (hg x)]
  have hy : ((Real.sqrt (g y):ℝ):ℂ)^2 = (g y:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (hg y)]
  unfold normalizeV
  linear_combination
    (((Real.sqrt (g y):ℝ):ℂ)^2 * hx + (g x:ℂ) * hy)*V x y*V y x

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem scalarV_hermitian (d : ι → ℝ) (A : Matrix ι ι ℝ) (η : Matrix κ κ ℂ)
    (hA : A.IsSymm) (hη : η.IsHermitian) : (scalarV d A η).IsHermitian := by
  ext x y
  have e := congrFun (congrFun hη.eq x.1) y.1
  change (starRingEnd ℂ) (η y.1 x.1) = η x.1 y.1 at e
  change (starRingEnd ℂ) (scalarV d A η y x) = scalarV d A η x y
  simp only [scalarV,map_mul,Complex.conj_ofReal]
  rw [e,hA.apply,add_comm (d y.2)]

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem majoranaV_hermitian (k : κ → ℝ×ℝ) (d : ι → ℝ) (A : Matrix ι ι ℝ)
    (η : Matrix κ κ ℂ) (hA : A.IsSymm) (hη : η.IsHermitian) :
    (majoranaV k d A η).IsHermitian := by
  ext x y
  have e := congrFun (congrFun hη.eq x.1.1) y.1.1
  change (starRingEnd ℂ) (η y.1.1 x.1.1) = η x.1.1 y.1.1 at e
  change (starRingEnd ℂ) (majoranaV k d A η y x) = majoranaV k d A η x y
  simp only [majoranaV,map_mul,Complex.conj_ofReal]
  rw [e,hA.apply,add_comm (d y.1.2)]
  congr 1
  have h := congrFun (congrFun (spinInsertion_adjoint (d x.1.2+d y.1.2)
    ((k y.1.1).1-(k x.1.1).1) ((k y.1.1).2-(k x.1.1).2)) x.2) y.2
  simpa only [Matrix.conjTranspose_apply,neg_sub,starRingEnd_apply] using h

def scalarB (k : κ → ℝ×ℝ) (d : ι → ℝ) (A : Matrix ι ι ℝ) (η : Matrix κ κ ℂ) :
    Matrix (Mode κ ι) (Mode κ ι) ℂ := normalizeV (freeInv k d) (scalarV d A η)

def majoranaB (k : κ → ℝ×ℝ) (d : ι → ℝ) (A : Matrix ι ι ℝ) (η : Matrix κ κ ℂ) :
    Matrix (Mode κ ι × Fin 2) (Mode κ ι × Fin 2) ℂ :=
  normalizeV (fun x => freeInv k d x.1) (majoranaV k d A η)

theorem scalarB_second (k : κ → ℝ×ℝ) (d : ι → ℝ) (A : Matrix ι ι ℝ) (η : Matrix κ κ ℂ)
    (hA : A.IsSymm) (hη : η.IsHermitian) :
    HasDerivAt (deriv (relLogDet (scalarB k d A η)))
      (-(scalarB k d A η * scalarB k d A η).trace.re) 0 :=
  relLogDet_second _ (normalization_hermitian _ _ (scalarV_hermitian d A η hA hη))

theorem majoranaB_second (k : κ → ℝ×ℝ) (d : ι → ℝ) (A : Matrix ι ι ℝ) (η : Matrix κ κ ℂ)
    (hA : A.IsSymm) (hη : η.IsHermitian) :
    HasDerivAt (deriv (relLogDet (majoranaB k d A η)))
      (-(majoranaB k d A η * majoranaB k d A η).trace.re) 0 :=
  relLogDet_second _ (normalization_hermitian _ _ (majoranaV_hermitian k d A η hA hη))
end Operator

#print axioms relLogDet_second
#print axioms spin_trace
#print axioms normalization_trace
#print axioms scalarB_second
#print axioms majoranaB_second

section PairTrace
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

def pairWeight (k : κ → ℝ×ℝ) (d : ι → ℝ) (A : Matrix ι ι ℝ) (η : Matrix κ κ ℂ)
    (x y : Mode κ ι) : ℂ :=
  (freeInv k d x : ℂ)*(freeInv k d y : ℂ)*η x.1 y.1*η y.1 x.1*(A x.2 y.2 : ℂ)^2

def pairP2 (k : κ → ℝ×ℝ) (x y : Mode κ ι) : ℝ :=
  ((k x.1).1-(k y.1).1)^2+((k x.1).2-(k y.1).2)^2

omit [DecidableEq κ] [DecidableEq ι] in
theorem scalarB_trace (k : κ → ℝ×ℝ) (d : ι → ℝ) (A : Matrix ι ι ℝ) (η : Matrix κ κ ℂ)
    (hA : A.IsSymm) :
    (scalarB k d A η * scalarB k d A η).trace =
      ∑ x, ∑ y, pairWeight k d A η x y * ((d x.2+d y.2:ℝ):ℂ)^2 := by
  have hn (x : Mode κ ι) : 0 ≤ freeInv k d x := by unfold freeInv magSq; positivity
  rw [scalarB,normalization_trace (freeInv k d) hn]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  unfold scalarV pairWeight
  rw [hA.apply x.2 y.2,add_comm (d y.2)]
  ring

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem majoranaV_spin_sum (k : κ → ℝ×ℝ) (d : ι → ℝ) (A : Matrix ι ι ℝ) (η : Matrix κ κ ℂ)
    (hA : A.IsSymm) (x y : Mode κ ι) :
    (∑ s : Fin 2, ∑ t : Fin 2,
      majoranaV k d A η (x,s) (y,t) * majoranaV k d A η (y,t) (x,s)) =
      η x.1 y.1*η y.1 x.1*(A x.2 y.2 : ℂ)^2 *
        ((2*((d x.2+d y.2)^2+pairP2 k x y):ℝ):ℂ) := by
  let X : ℂ := η x.1 y.1*η y.1 x.1*(A x.2 y.2 : ℂ)^2
  have hp := spin_trace (d x.2+d y.2) ((k x.1).1-(k y.1).1) ((k x.1).2-(k y.1).2)
  rw [show ((2*((d x.2+d y.2)^2+pairP2 k x y):ℝ):ℂ) =
      ∑ i : Fin 2, ∑ j : Fin 2,
      spinInsertion (d x.2+d y.2) ((k x.1).1-(k y.1).1) ((k x.1).2-(k y.1).2) i j *
        spinInsertion (d x.2+d y.2) (-((k x.1).1-(k y.1).1))
          (-((k x.1).2-(k y.1).2)) j i by
    rw [hp]
    unfold pairP2
    congr 1
    ring]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  simp only [majoranaV,neg_sub]
  rw [hA.apply x.2 y.2,add_comm (d y.2)]
  ring

omit [DecidableEq κ] [DecidableEq ι] in
theorem majoranaB_trace (k : κ → ℝ×ℝ) (d : ι → ℝ) (A : Matrix ι ι ℝ) (η : Matrix κ κ ℂ)
    (hA : A.IsSymm) :
    (majoranaB k d A η * majoranaB k d A η).trace =
      ∑ x, ∑ y, pairWeight k d A η x y * ((2*((d x.2+d y.2)^2+pairP2 k x y):ℝ):ℂ) := by
  have hn (x : Mode κ ι × Fin 2) : 0 ≤ freeInv k d x.1 := by unfold freeInv magSq; positivity
  have hN := normalization_trace (J := Mode κ ι × Fin 2)
    (fun x : Mode κ ι × Fin 2 => freeInv k d x.1) hn (majoranaV k d A η)
  rw [majoranaB,hN]
  have embed (f : Mode κ ι × Fin 2 → ℂ) :
      (∑ z, f z) = ∑ x, ∑ a, f (x,a) := Fintype.sum_prod_type f
  simp only [embed]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  unfold pairWeight
  rw [show (freeInv k d x : ℂ)*(freeInv k d y : ℂ)*η x.1 y.1*η y.1 x.1*
      (A x.2 y.2 : ℂ)^2 * ((2*((d x.2+d y.2)^2+pairP2 k x y):ℝ):ℂ) =
        (freeInv k d x : ℂ)*(freeInv k d y : ℂ) *
        (η x.1 y.1*η y.1 x.1*(A x.2 y.2 : ℂ)^2 *
        ((2*((d x.2+d y.2)^2+pairP2 k x y):ℝ):ℂ)) by ring,
    ← majoranaV_spin_sum k d A η hA x y]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- The physical scalar multiplicity appears as hbar/2; the spinor
multiplicity is already retained in the trace with the coefficient −hbar/4. -/
theorem scalar_action_hessian (hbar : ℝ) (k : κ → ℝ×ℝ) (d : ι → ℝ)
    (A : Matrix ι ι ℝ) (η : Matrix κ κ ℂ) (hA : A.IsSymm) (hη : η.IsHermitian) :
    HasDerivAt (deriv (fun t => hbar/2*relLogDet (scalarB k d A η) t))
      (-hbar/2*(∑ x, ∑ y, pairWeight k d A η x y * ((d x.2+d y.2:ℝ):ℂ)^2).re) 0 := by
  rw [deriv_const_mul_field']
  have h := (scalarB_second k d A η hA hη).const_mul (hbar/2)
  rw [scalarB_trace k d A η hA] at h
  convert h using 1
  ring

theorem majorana_action_hessian (hbar : ℝ) (k : κ → ℝ×ℝ) (d : ι → ℝ)
    (A : Matrix ι ι ℝ) (η : Matrix κ κ ℂ) (hA : A.IsSymm) (hη : η.IsHermitian) :
    HasDerivAt (deriv (fun t => -hbar/4*relLogDet (majoranaB k d A η) t))
      (hbar/4*(∑ x, ∑ y, pairWeight k d A η x y *
        ((2*((d x.2+d y.2)^2+pairP2 k x y):ℝ):ℂ)).re) 0 := by
  rw [deriv_const_mul_field']
  have h := (majoranaB_second k d A η hA hη).const_mul (-hbar/4)
  rw [majoranaB_trace k d A η hA] at h
  convert h using 1
  ring
end PairTrace

#print axioms scalarB_trace
#print axioms majoranaB_trace

#print axioms scalar_action_hessian
#print axioms majorana_action_hessian


section OriginalQuadratic
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The normalization is an exact congruence of the unnormalized
finite free operator plus its affine insertion. -/
theorem originalOperator_normalized (h : J → ℝ) (hh : ∀ x, 0 < h x)
    (V : Matrix J J ℂ) (t : ℝ) :
    let S : Matrix J J ℂ := diagonal (fun x => (Real.sqrt (h x)⁻¹ : ℂ))
    S * (diagonal (fun x => (h x : ℂ))+(Complex.ofReal t) • V) * S =
      1+(Complex.ofReal t) • normalizeV (fun x => (h x)⁻¹) V := by
  let S : Matrix J J ℂ := diagonal (fun x => (Real.sqrt (h x)⁻¹ : ℂ))
  have hs (x : J) : ((Real.sqrt (h x)⁻¹ : ℝ):ℂ)^2 * (h x : ℂ) = 1 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (inv_nonneg.2 (hh x).le),← Complex.ofReal_mul,
      inv_mul_cancel₀ (hh x).ne',Complex.ofReal_one]
  change S * (diagonal (fun x => (h x : ℂ))+(Complex.ofReal t) • V) * S =
      1+(Complex.ofReal t) • normalizeV (fun x => (h x)⁻¹) V
  ext x y
  simp only [S,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,normalizeV]
  by_cases hxy : x=y
  · subst y
    rw [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    linear_combination hs x
  · rw [Matrix.diagonal_apply_ne _ hxy,Matrix.one_apply_ne hxy,zero_add,zero_add]
    ring

/-- Its actual relative determinant is the determinant of the normalized
form, with no arbitrary choice of normalization at nonzero amplitude. -/
theorem originalOperator_det_ratio (h : J → ℝ) (hh : ∀ x, 0 < h x)
    (V : Matrix J J ℂ) (t : ℝ) :
    (diagonal (fun x => (h x : ℂ)) + (Complex.ofReal t) • V).det /
      (diagonal (fun x => (h x : ℂ))).det =
      (1+(Complex.ofReal t) • normalizeV (fun x => (h x)⁻¹) V).det := by
  let D : Matrix J J ℂ := diagonal (fun x => (h x : ℂ))
  let S : Matrix J J ℂ := diagonal (fun x => (Real.sqrt (h x)⁻¹ : ℂ))
  have h0 := originalOperator_normalized h hh V 0
  change S * (D+(Complex.ofReal (0:ℝ)) • V) * S = _ at h0
  simp only [Complex.ofReal_zero,zero_smul,add_zero] at h0
  have hd := congrArg Matrix.det h0
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_one] at hd
  have hd' : D.det ≠ 0 := by
    intro hz
    rw [hz,mul_zero,zero_mul] at hd
    norm_num at hd
  have h1 := originalOperator_normalized h hh V t
  change S * (D+(Complex.ofReal t) • V) * S = _ at h1
  rw [← h1,Matrix.det_mul,Matrix.det_mul]
  change (D+(Complex.ofReal t) • V).det / D.det =
    S.det * (D+(Complex.ofReal t) • V).det * S.det
  apply (div_eq_iff hd').2
  linear_combination -(D+(Complex.ofReal t) • V).det * hd
end OriginalQuadratic

#print axioms originalOperator_det_ratio

end SAQG.Quantum.RotatingGuide
