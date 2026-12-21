import Quantum.ContactDeterminant
import Quantum.RotatingLocalMass

/-! Finite Fourier regulator: second local insertion, its exact zero
transfer trace, and cancellation in the momentum-dependent Hessian
difference at fixed regulator and matched quadratic profile mass. -/

open Complex Matrix Filter
open scoped BigOperators Matrix Topology Matrix.Norms.Elementwise
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace SAQG.Quantum.RotatingContact
open scoped SAQG.Quantum.ContactMatrixNorm
open SAQG.Quantum.ContactDeterminant SAQG.Quantum.RotatingGuide

/-- The Fourier coefficient of the squared load profile. The finite set
contains all occupied coefficients of the first profile. -/
def squareProfile (s : Finset (ℤ×ℤ)) (f : ℤ×ℤ → ℂ) (p : ℤ×ℤ) : ℂ :=
  ∑ q ∈ s, f q * f (p-q)

def profileMass (s : Finset (ℤ×ℤ)) (f : ℤ×ℤ → ℂ) : ℝ := ∑ q ∈ s, ‖f q‖^2

theorem squareProfile_zero (s : Finset (ℤ×ℤ)) (f : ℤ×ℤ → ℂ)
    (hreal : ∀ q, f (-q) = (starRingEnd ℂ) (f q)) :
    squareProfile s f 0 = (Complex.ofReal (profileMass s f)) := by
  simp only [squareProfile,profileMass,zero_sub,hreal,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro q _
  simpa only [Complex.ofReal_pow,starRingEnd_apply] using Complex.mul_conj' (f q)

def profileMatrix {κ : Type*} (k : κ → ℤ×ℤ) (f : ℤ×ℤ → ℂ) : Matrix κ κ ℂ :=
  fun i j => f (k i-k j)

def realMomentum {κ : Type*} (k : κ → ℤ×ℤ) (i : κ) : ℝ×ℝ := ((k i).1,(k i).2)

theorem profileMatrix_hermitian {κ : Type*} (k : κ → ℤ×ℤ) (f : ℤ×ℤ → ℂ)
    (hreal : ∀ q, f (-q) = (starRingEnd ℂ) (f q)) :
    (profileMatrix k f).IsHermitian := by
  ext i j
  change (starRingEnd ℂ) (f (k j-k i)) = f (k i-k j)
  rw [← hreal,neg_sub]

/-- Scalar: the Fourier transform of the mass-square second insertion. -/
def scalarContactV {κ ι : Type*} (S : Matrix ι ι ℝ) (ξ : Matrix κ κ ℂ) :
    Matrix (Mode κ ι) (Mode κ ι) ℂ := fun x y => ξ x.1 y.1 * (S x.2 y.2 : ℂ)

/-- Majorana: the square insertion plus the derivative insertion of
the second signed mass variation. The latter has exactly zero
diagonal in Fourier momentum, independently of spin. -/
def majoranaContactV {κ ι : Type*} (k : κ → ℝ×ℝ) (S D : Matrix ι ι ℝ)
    (ξ : Matrix κ κ ℂ) : Matrix (Mode κ ι × Fin 2) (Mode κ ι × Fin 2) ℂ := fun x y =>
  ξ x.1.1 y.1.1 * ((S x.1.2 y.1.2:ℂ) * spinInsertion 1 0 0 x.2 y.2 +
    (D x.1.2 y.1.2:ℂ) * spinInsertion 0 ((k x.1.1).1-(k y.1.1).1)
      ((k x.1.1).2-(k y.1.1).2) x.2 y.2)

theorem majoranaContactV_diag {κ ι : Type*} (k : κ → ℝ×ℝ) (S D : Matrix ι ι ℝ)
    (ξ : Matrix κ κ ℂ) (x : Mode κ ι × Fin 2) :
    majoranaContactV k S D ξ x x = scalarContactV S ξ x.1 x.1 := by
  obtain ⟨⟨i,j⟩,s⟩ := x
  fin_cases s <;> simp [majoranaContactV,scalarContactV,spinInsertion]

theorem normalizedContact_trace {J : Type*} [Fintype J]
    (g : J → ℝ) (hg : ∀ x, 0 ≤ g x) (V : Matrix J J ℂ) :
    (normalizeV g V).trace = ∑ x, (g x : ℂ)*V x x := by
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_congr rfl
  intro i _
  have h : ((Real.sqrt (g i):ℝ):ℂ)^2 = (g i:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (hg i)]
  unfold normalizeV
  linear_combination V i i * h

section Regulator
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

def scalarC (k : κ → ℤ×ℤ) (d : ι → ℝ) (S : Matrix ι ι ℝ) (s : Finset (ℤ×ℤ))
    (f : ℤ×ℤ → ℂ) : Matrix (Mode κ ι) (Mode κ ι) ℂ :=
  normalizeV (freeInv (realMomentum k) d) (scalarContactV S (profileMatrix k (squareProfile s f)))

def majoranaC (k : κ → ℤ×ℤ) (d : ι → ℝ) (S D : Matrix ι ι ℝ) (s : Finset (ℤ×ℤ))
    (f : ℤ×ℤ → ℂ) : Matrix (Mode κ ι × Fin 2) (Mode κ ι × Fin 2) ℂ :=
  normalizeV (fun x => freeInv (realMomentum k) d x.1)
    (majoranaContactV (realMomentum k) S D (profileMatrix k (squareProfile s f)))

omit [DecidableEq κ] [DecidableEq ι] in
theorem scalarC_trace (k : κ → ℤ×ℤ) (d : ι → ℝ) (S : Matrix ι ι ℝ)
    (s : Finset (ℤ×ℤ)) (f : ℤ×ℤ → ℂ)
    (hreal : ∀ q, f (-q) = (starRingEnd ℂ) (f q)) :
    (scalarC k d S s f).trace =
      ∑ x : Mode κ ι, (freeInv (realMomentum k) d x : ℂ) *
        ((profileMass s f : ℂ) * (S x.2 x.2:ℂ)) := by
  have hn (x : Mode κ ι) : 0 ≤ freeInv (realMomentum k) d x := by
    unfold freeInv SAQG.Full.Dynamics.magSq; positivity
  unfold scalarC
  rw [normalizedContact_trace _ hn]
  simp [scalarContactV,profileMatrix,squareProfile_zero s f hreal]

omit [DecidableEq κ] [DecidableEq ι] in
theorem majoranaC_trace (k : κ → ℤ×ℤ) (d : ι → ℝ) (S D : Matrix ι ι ℝ)
    (s : Finset (ℤ×ℤ)) (f : ℤ×ℤ → ℂ) :
    (majoranaC k d S D s f).trace = 2*(scalarC k d S s f).trace := by
  have hn (x : Mode κ ι × Fin 2) : 0 ≤ freeInv (realMomentum k) d x.1 := by
    unfold freeInv SAQG.Full.Dynamics.magSq; positivity
  have hN := normalizedContact_trace (J:=Mode κ ι × Fin 2)
    (fun x : Mode κ ι × Fin 2 => freeInv (realMomentum k) d x.1) hn
    (majoranaContactV (realMomentum k) S D (profileMatrix k (squareProfile s f)))
  have hm (x : Mode κ ι) : 0 ≤ freeInv (realMomentum k) d x := by
    unfold freeInv SAQG.Full.Dynamics.magSq; positivity
  rw [majoranaC,hN,scalarC,normalizedContact_trace _ hm]
  simp only [majoranaContactV_diag]
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fin.sum_univ_two]
  ring

omit [DecidableEq κ] [DecidableEq ι] in
theorem scalarC_same_profile (k : κ → ℤ×ℤ) (d : ι → ℝ) (S : Matrix ι ι ℝ)
    (s t : Finset (ℤ×ℤ)) (f g : ℤ×ℤ → ℂ)
    (hf : ∀ q, f (-q) = (starRingEnd ℂ) (f q))
    (hg : ∀ q, g (-q) = (starRingEnd ℂ) (g q))
    (hm : profileMass s f = profileMass t g) :
    (scalarC k d S s f).trace = (scalarC k d S t g).trace := by
  rw [scalarC_trace k d S s f hf,scalarC_trace k d S t g hg,hm]

omit [DecidableEq κ] [DecidableEq ι] in
theorem majoranaC_same_profile (k : κ → ℤ×ℤ) (d : ι → ℝ) (S D : Matrix ι ι ℝ)
    (s t : Finset (ℤ×ℤ)) (f g : ℤ×ℤ → ℂ)
    (hf : ∀ q, f (-q) = (starRingEnd ℂ) (f q))
    (hg : ∀ q, g (-q) = (starRingEnd ℂ) (g q))
    (hm : profileMass s f = profileMass t g) :
    (majoranaC k d S D s f).trace = (majoranaC k d S D t g).trace := by
  simp only [majoranaC_trace,scalarC_same_profile k d S s t f g hf hg hm]

end Regulator

section FullHessian
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The actual finite two-jet, including the normally omitted contact.
Higher terms of any smooth exact path are covered by
`complete_logDet_second`. -/
def fullJet (B C : Matrix J J ℂ) (t : ℝ) : Matrix J J ℂ :=
  1+t • B+(t^2/2) • C

def completedLogDet (B C : Matrix J J ℂ) (t : ℝ) : ℝ := realLogDet (fullJet B C t)

theorem completedLogDet_second (B C : Matrix J J ℂ) (hB : B.IsHermitian) :
    HasDerivAt (deriv (completedLogDet B C)) (C.trace.re-(B*B).trace.re) 0 := by
  have h (t : ℝ) : HasDerivAt (fullJet B C) (B+t • C) t := by
    have hL : HasDerivAt (fun u : ℝ => 1+u • B) B t := by
      have h := ((hasDerivAt_id t).smul_const B).const_add (1 : Matrix J J ℂ)
      rw [one_smul] at h
      exact h
    have hS : HasDerivAt (fun u : ℝ => u^2/2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1
      norm_num
    exact hL.fun_add (hS.smul_const C)
  have hC : HasDerivAt (fun t : ℝ => B+t • C) C 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const C).const_add B
    rw [one_smul] at h
    exact h
  exact complete_logDet_second (fullJet B C) (fun t : ℝ => B+t • C) B C hB
    (by simp [fullJet]) (by simp) (Eventually.of_forall h) hC

private theorem completed_differentiable_eventually (B C : Matrix J J ℂ) :
    ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ (completedLogDet B C) t := by
  have hd : Differentiable ℝ (fullJet B C) := by unfold fullJet; fun_prop
  have hcont : Continuous (fun t : ℝ => (fullJet B C t).det.re) :=
    Complex.continuous_re.comp hd.continuous.matrix_det
  have hn : ∀ᶠ t : ℝ in 𝓝 0, (fullJet B C t).det.re ≠ 0 :=
    hcont.continuousAt.eventually
      (IsOpen.mem_nhds isOpen_compl_singleton (by simp [fullJet]))
  filter_upwards [hn] with t ht
  exact (realLogDet_differentiable (fullJet B C t) ht).comp t (hd t)

/-- The comparison keeps the same regulated modes and the same zero
coefficient of the squared profile. Only then does the local contact
cancel, leaving precisely the existing two-insertion response. -/
theorem same_trace_cancels (B C B' C' : Matrix J J ℂ)
    (hB : B.IsHermitian) (hB' : B'.IsHermitian)
    (hC : C.trace = C'.trace) :
    HasDerivAt (deriv (fun t => completedLogDet B C t-completedLogDet B' C' t))
      ((B'*B').trace.re-(B*B).trace.re) 0 := by
  have h := (completedLogDet_second B C hB).sub (completedLogDet_second B' C' hB')
  have hEq : (fun t => deriv (fun t => completedLogDet B C t-completedLogDet B' C' t) t)
      =ᶠ[𝓝 0] fun t => deriv (completedLogDet B C) t-deriv (completedLogDet B' C') t := by
    filter_upwards [completed_differentiable_eventually B C,
      completed_differentiable_eventually B' C'] with t ht hu
    exact deriv_fun_sub ht hu
  rw [hC] at h
  have hv : C'.trace.re-(B*B).trace.re-(C'.trace.re-(B'*B').trace.re) =
      (B'*B').trace.re-(B*B).trace.re := by ring
  rw [hv] at h
  exact h.congr_of_eventuallyEq hEq
theorem same_trace_matches_affine (B C B' C' : Matrix J J ℂ)
    (hB : B.IsHermitian) (hB' : B'.IsHermitian) (hC : C.trace = C'.trace) :
    deriv (deriv (fun t => completedLogDet B C t-completedLogDet B' C' t)) 0 =
      deriv (deriv (fun t => relLogDet B t-relLogDet B' t)) 0 := by
  have hh := same_trace_cancels B C B' C' hB hB' hC
  have hz := same_trace_cancels B 0 B' 0 hB hB' rfl
  have h₁ (X : Matrix J J ℂ) : completedLogDet X 0 = relLogDet X := by
    funext t
    unfold completedLogDet fullJet realLogDet relLogDet
    rw [smul_zero,add_zero,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
    rfl
  rw [h₁ B,h₁ B'] at hz
  exact hh.deriv.trans hz.deriv.symm

end FullHessian

section ApplyRegulator
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

theorem scalar_same_regulator_matches_affine (k : κ → ℤ×ℤ) (d : ι → ℝ) (A S : Matrix ι ι ℝ)
    (s t : Finset (ℤ×ℤ)) (f g : ℤ×ℤ → ℂ) (hA : A.IsSymm)
    (hf : ∀ q, f (-q) = (starRingEnd ℂ) (f q))
    (hg : ∀ q, g (-q) = (starRingEnd ℂ) (g q))
    (hm : profileMass s f = profileMass t g) :
    let B := scalarB (realMomentum k) d A (profileMatrix k f)
    let B' := scalarB (realMomentum k) d A (profileMatrix k g)
    let C := scalarC k d S s f
    let C' := scalarC k d S t g
    deriv (deriv (fun u => completedLogDet B C u-completedLogDet B' C' u)) 0 =
      deriv (deriv (fun u => relLogDet B u-relLogDet B' u)) 0 := by
  apply same_trace_matches_affine
  · exact normalization_hermitian _ _ (scalarV_hermitian d A _ hA
      (profileMatrix_hermitian k f hf))
  · exact normalization_hermitian _ _ (scalarV_hermitian d A _ hA
      (profileMatrix_hermitian k g hg))
  · exact scalarC_same_profile k d S s t f g hf hg hm

theorem majorana_same_regulator_matches_affine (k : κ → ℤ×ℤ) (d : ι → ℝ)
    (A S D : Matrix ι ι ℝ) (s t : Finset (ℤ×ℤ)) (f g : ℤ×ℤ → ℂ) (hA : A.IsSymm)
    (hf : ∀ q, f (-q) = (starRingEnd ℂ) (f q))
    (hg : ∀ q, g (-q) = (starRingEnd ℂ) (g q))
    (hm : profileMass s f = profileMass t g) :
    let B := majoranaB (realMomentum k) d A (profileMatrix k f)
    let B' := majoranaB (realMomentum k) d A (profileMatrix k g)
    let C := majoranaC k d S D s f
    let C' := majoranaC k d S D t g
    deriv (deriv (fun u => completedLogDet B C u-completedLogDet B' C' u)) 0 =
      deriv (deriv (fun u => relLogDet B u-relLogDet B' u)) 0 := by
  apply same_trace_matches_affine
  · exact normalization_hermitian _ _ (majoranaV_hermitian (realMomentum k) d A _ hA
      (profileMatrix_hermitian k f hf))
  · exact normalization_hermitian _ _ (majoranaV_hermitian (realMomentum k) d A _ hA
      (profileMatrix_hermitian k g hg))
  · exact majoranaC_same_profile k d S D s t f g hf hg hm
end ApplyRegulator

#print axioms squareProfile_zero
#print axioms scalarC_same_profile
#print axioms majoranaC_same_profile
#print axioms completedLogDet_second
#print axioms same_trace_cancels
#print axioms scalar_same_regulator_matches_affine
#print axioms majorana_same_regulator_matches_affine

section FixedFrame
open SAQG.Quantum.RotatingLocalMass
variable {ν : Type*} [Fintype ν] [DecidableEq ν]

abbrev Block (ν : Type*) := Matrix (ν × SAQG.Quantum.Copy) (ν × SAQG.Quantum.Copy) ℝ

/-- Constant reference frame, not a moving eigenbasis inserted into the
derivative. Its orthogonality is needed to identify the reference free
propagator, not for this linear differentiation identity. -/
def frameMap (U : Block ν) : Block ν →L[ℝ] Block ν :=
  ({ toFun := fun X => Uᵀ * X * U
     map_add' := fun X Y => by rw [Matrix.mul_add,Matrix.add_mul]
     map_smul' := fun t X => by rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] } :
    Block ν →ₗ[ℝ] Block ν).toContinuousLinearMap

theorem map_contact_second {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W)
    (f : ℝ → V) (x : ℝ) (C : V)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (h : HasDerivAt (deriv f) C x) :
    HasDerivAt (deriv (fun t => L (f t))) (L C) x := by
  have hC := L.hasFDerivAt.comp_hasDerivAt x h
  apply hC.congr_of_eventuallyEq
  filter_upwards [hf] with y hy
  exact (L.hasFDerivAt.comp_hasDerivAt y hy.hasDerivAt).deriv

theorem actual_square_contact_in_frame (U : Block ν) (H : Matrix ν ν ℝ) (e : ν → ℝ)
    (he : ∑ i, e i^2=1) (a b x : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv (fun t => frameMap U (localSquare H e a b t)))
      (frameMap U (sqrtCurvature x • commutatorDirection H e)) x := by
  apply map_contact_second _ _ _ _ _ (localSquare_second H e he a b x hx)
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (localSquare_hasDeriv H e he a b y hy).differentiableAt

omit [DecidableEq ν] in
theorem actual_signed_contact_in_frame (U : Block ν) (H : Matrix ν ν ℝ) (e : ν → ℝ)
    (a b x : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv (fun t => frameMap U (loadMass H e a b t)))
      (frameMap U (sqrtCurvature x • loadDirection e)) x := by
  apply map_contact_second _ _ _ _ _ (loadMass_second H e a b x hx)
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (loadMass_hasDeriv H e a b y hy).differentiableAt
end FixedFrame

#print axioms actual_square_contact_in_frame
#print axioms actual_signed_contact_in_frame

end SAQG.Quantum.RotatingContact
