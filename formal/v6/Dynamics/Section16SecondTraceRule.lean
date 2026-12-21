import Dynamics.Section16SecondTraceCFC
import Dynamics.LoadedPair
import Mathlib.Algebra.Field.GeomSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


/-! The true polynomial matrix derivative in a fixed spectral frame,
and the continuous divided-difference kernel including coincident
arguments. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
open scoped Matrix Matrix.Norms.L2Operator Polynomial Topology
open Matrix MeasureTheory Set Filter Polynomial
namespace SAQG.Full.Dynamics.Section16SecondTrace

noncomputable def dividedKernel (f f₁ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x=y then f₁ x else (f y-f x)/(y-x)

theorem dividedKernel_eq_segment (f f₁ : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f₁ x) x)
    (hc : Continuous f₁) (x y : ℝ) :
    dividedKernel f f₁ x y = ∫ t in (0:ℝ)..1, f₁ ((1-t)*x+t*y) := by
  classical
  by_cases h : x=y
  · subst y
    have he (t : ℝ) : (1-t)*x+t*x=x := by ring
    simp [dividedKernel,he]
  · let a (t : ℝ) := (1-t)*x+t*y
    let g (t : ℝ) := f₁ (a t)
    have hG : Continuous g := hc.comp (by unfold a; fun_prop)
    have hA (t : ℝ) : HasDerivAt a (y-x) t := by
      have hA' (r : ℝ) : a r=x+r*(y-x) := by unfold a; ring
      rw [show a=fun r : ℝ => x+r*(y-x) from funext hA']
      simpa using ((hasDerivAt_id t).mul_const (y-x)).const_add x
    have hD (t : ℝ) : HasDerivAt (fun r => f (a r)) (g t*(y-x)) t := by
      simpa [g,Function.comp_def,smul_eq_mul,mul_comm] using (hf (a t)).scomp t (hA t)
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hD t) ((hG.mul continuous_const).intervalIntegrable (0:ℝ) 1)
    have hEnd : (∫ t in (0:ℝ)..1, g t)*(y-x)=f y-f x := by
      rw [intervalIntegral.integral_mul_const] at hI
      simpa [a] using hI
    unfold dividedKernel
    rw [if_neg h]
    apply (div_eq_iff (sub_ne_zero.mpr (Ne.symm h))).2
    exact hEnd.symm

private theorem geom_rate_monomial (x y : ℝ) (n : ℕ) :
    (∑ j∈Finset.range n, x^(n.pred-j)*y^j)=
      (if x=y then (n:ℝ)*x^(n-1) else (y^n-x^n)/(y-x)) := by
  classical
  have he : (∑ j∈Finset.range n, x^(n.pred-j)*y^j)=
      ∑ j∈Finset.range n, y^j*x^(n-1-j) := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [Nat.pred_eq_sub_one,mul_comm]
  rw [he]
  split_ifs with h
  · subst y
    exact geom_sum₂_self x n
  · exact (Commute.all y x).geom_sum₂ (Ne.symm h) n

theorem poly_divided_eq_summed_geometry (P : ℝ[X]) (x y : ℝ) :
    dividedKernel P.eval P.derivative.eval x y =
      ∑ n∈Finset.range (P.natDegree+1), P.coeff n *
        ∑ j∈Finset.range n, x^(n.pred-j)*y^j := by
  classical
  simp_rw [geom_rate_monomial]
  by_cases h : x=y
  · subst y
    simp only [dividedKernel,if_pos rfl]
    have he := congrArg (fun Q : ℝ[X] => Q.derivative.eval x) P.as_sum_range_C_mul_X_pow
    exact he.trans (by simp [derivative_sum,derivative_C_mul,derivative_X_pow,
      eval_finsetSum,eval_mul,eval_C,eval_pow,mul_assoc])
  · simp only [dividedKernel,if_neg h]
    rw [Polynomial.eval_eq_sum_range y, Polynomial.eval_eq_sum_range x,←Finset.sum_sub_distrib,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n _
    ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

theorem polynomialRate_diagonal_entry (P : ℝ[X]) (d : ι → ℝ) (H : M)
    (i j : ι) :
    polynomialRate P (diagonal d) H i j=
      H i j*dividedKernel P.eval P.derivative.eval (d i) (d j) := by
  rw [poly_divided_eq_summed_geometry]
  unfold polynomialRate
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_pow,
    Matrix.diagonal_mul,Matrix.mul_diagonal,Pi.pow_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem polynomialRate_conj (P : ℝ[X]) (A H : M) (U : Matrix.unitaryGroup ι ℝ) :
    (Unitary.conjStarAlgAut ℝ M U) (polynomialRate P A H) =
      polynomialRate P ((Unitary.conjStarAlgAut ℝ M U) A)
        ((Unitary.conjStarAlgAut ℝ M U) H) := by
  simp [polynomialRate,map_sum,map_mul,map_pow,map_smul]

#print axioms dividedKernel_eq_segment
#print axioms polynomialRate_diagonal_entry
#print axioms polynomialRate_conj
end SAQG.Full.Dynamics.Section16SecondTrace


/-! Derivative of the true matrix CFC, read in one fixed spectral frame,
and the first trace derivative for the actual loaded rank-one matrix.
No derivative of the eigenbasis is taken. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open scoped Matrix Matrix.Norms.L2Operator Polynomial Topology
open Filter Set Matrix Polynomial SAQG.Quantum
namespace SAQG.Full.Dynamics.Section16SecondTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

noncomputable def trueFrame {A : M} (hA : A.IsHermitian) : M := hA.eigenvectorUnitary

theorem trueFrame_right {A : M} (hA : A.IsHermitian) : trueFrame hA*(trueFrame hA)ᵀ=1 := by
  rw [transpose_star_real]
  exact Unitary.coe_mul_star_self hA.eigenvectorUnitary

theorem trueFrame_left {A : M} (hA : A.IsHermitian) : (trueFrame hA)ᵀ*trueFrame hA=1 := by
  rw [transpose_star_real]
  exact Unitary.coe_star_mul_self hA.eigenvectorUnitary

theorem cfc_frame {A : M} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A=trueFrame hA*diagonal (fun i => f (hA.eigenvalues i))*(trueFrame hA)ᵀ := by
  rw [hA.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id]
  change trueFrame hA*diagonal (fun i => f (hA.eigenvalues i))*star (trueFrame hA)=_
  rw [transpose_star_real]

noncomputable def spectralRateKernel (f f₁ : ℝ → ℝ) {A : M}
    (hA : A.IsHermitian) (H : M) : M := fun i j =>
  (((trueFrame hA)ᵀ*H*trueFrame hA) i j)*
    dividedKernel f f₁ (hA.eigenvalues i) (hA.eigenvalues j)

theorem cfc_affine_hasDeriv_in_fixed_frame (f f₁ : ℝ → ℝ) (X H : M) (c : ℝ)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (h : ∀ d : ℝ, (X+d • H).IsHermitian) :
    HasDerivAt (fun d : ℝ => cfc f (X+d • H))
      (trueFrame (h c)*spectralRateKernel f f₁ (h c) H*(trueFrame (h c))ᵀ) c := by
  classical
  let A : M := X+c • H
  let hA : A.IsHermitian := h c
  let U : M := trueFrame hA
  let D := diagonal hA.eigenvalues
  let V := hA.eigenvectorUnitary
  let E := Unitary.conjStarAlgAut ℝ M (star V)
  let s : Finset ℝ := Finset.univ.image hA.eigenvalues
  have hSpec (x : ℝ) : x∈s ↔ x∈spectrum ℝ A := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    simp [s]
  obtain ⟨P,hP,hP₁⟩ := exists_polynomial_first_jets s f f₁
  have hRate := cfc_affine_hasDeriv_of_first_jets f f₁ X H c
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt) hf h P
    (fun x hx => hP x ((hSpec x).mpr hx)) (fun x hx => hP₁ x ((hSpec x).mpr hx))
  have hU1 : Uᵀ*U=1 := trueFrame_left hA
  have hU2 : U*Uᵀ=1 := trueFrame_right hA
  have hE (Z : M) : E Z=Uᵀ*Z*U := by
    unfold E
    rw [Unitary.conjStarAlgAut_star_apply]
    change star U*Z*U=_
    rw [transpose_star_real]
  have hAd : A=U*D*Uᵀ := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id] at hs
    change A=U*D*star U at hs
    rwa [transpose_star_real]
  have hEA : E A=D := by
    rw [hE,hAd]
    calc
      _ = (Uᵀ*U)*D*(Uᵀ*U) := by noncomm_ring
      _ = _ := by rw [hU1,one_mul,mul_one]
  have hER : E (polynomialRate P A H)=spectralRateKernel f f₁ hA H := by
    have hC := polynomialRate_conj P A H (star V)
    change E (polynomialRate P A H)=polynomialRate P (E A) (E H) at hC
    rw [hEA,hE H] at hC
    rw [hC]
    ext i j
    rw [show D=diagonal hA.eigenvalues from rfl,polynomialRate_diagonal_entry]
    change ((Uᵀ*H*U) i j)*dividedKernel P.eval P.derivative.eval (hA.eigenvalues i) (hA.eigenvalues j)=
      ((Uᵀ*H*U) i j)*dividedKernel f f₁ (hA.eigenvalues i) (hA.eigenvalues j)
    have hi : hA.eigenvalues i ∈ s := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have hj : hA.eigenvalues j ∈ s := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    simp only [dividedKernel,hP _ hi,hP _ hj,hP₁ _ hi]
  have hBack : polynomialRate P A H=U*spectralRateKernel f f₁ hA H*Uᵀ := by
    rw [←hER,hE]
    calc
      _ = (U*Uᵀ)*polynomialRate P A H*(U*Uᵀ) := by rw [hU2,one_mul,mul_one]
      _ = _ := by noncomm_ring
  rw [hBack] at hRate
  exact hRate

private noncomputable def traceCLM : M →L[ℝ] ℝ :=
  ⟨traceLinearMap ι ℝ ℝ, (traceLinearMap ι ℝ ℝ).continuous_of_finiteDimensional⟩

theorem trace_frame {A : M} (hA : A.IsHermitian) (K : M) :
    trace (trueFrame hA*K*(trueFrame hA)ᵀ)=trace K := by
  rw [trace_mul_comm,←Matrix.mul_assoc,trueFrame_left,one_mul]

theorem trace_left_frame (U W K : M) :
    trace (W*(U*K*Uᵀ))=trace ((Uᵀ*W*U)*K) := by
  rw [show W*(U*K*Uᵀ)=((W*U)*K)*Uᵀ by noncomm_ring,trace_mul_comm]
  congr 1
  noncomm_ring

theorem actual_trace_cfc_eigen_sum {A : M} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    trace (cfc f A)=∑ i, f (hA.eigenvalues i) := by
  rw [cfc_frame hA f,trace_frame,trace_diagonal]

theorem cfc_affine_trace_first (f f₁ : ℝ → ℝ) (X H : M) (c : ℝ)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (h : ∀ d : ℝ, (X+d • H).IsHermitian) :
    HasDerivAt (fun d : ℝ => trace (cfc f (X+d • H)))
      (trace (H*cfc f₁ (X+c • H))) c := by
  have hD := traceCLM.hasFDerivAt.comp_hasDerivAt c (cfc_affine_hasDeriv_in_fixed_frame f f₁ X H c hf h)
  change HasDerivAt (fun d : ℝ => trace (cfc f (X+d • H)))
    (trace (trueFrame (h c)*spectralRateKernel f f₁ (h c) H*(trueFrame (h c))ᵀ)) c at hD
  have he : trace (spectralRateKernel f f₁ (h c) H)=trace (H*cfc f₁ (X+c • H)) := by
    rw [cfc_frame (h c) f₁, trace_left_frame]
    unfold trace diag
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_diagonal]
    simp [spectralRateKernel,dividedKernel]
  rw [trace_frame,he] at hD
  exact hD

theorem cfc_affine_weighted_trace_hasDeriv (f f₁ : ℝ → ℝ) (X H W : M) (c : ℝ)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (h : ∀ d : ℝ, (X+d • H).IsHermitian) :
    HasDerivAt (fun d : ℝ => trace (W*cfc f (X+d • H)))
      (trace (((trueFrame (h c))ᵀ*W*trueFrame (h c))*spectralRateKernel f f₁ (h c) H)) c := by
  let L := (traceCLM (ι := ι)).comp (ContinuousLinearMap.mul ℝ M W)
  have hD := L.hasFDerivAt.comp_hasDerivAt c (cfc_affine_hasDeriv_in_fixed_frame f f₁ X H c hf h)
  change HasDerivAt (fun d : ℝ => trace (W*cfc f (X+d • H)))
    (trace (W*(trueFrame (h c)*spectralRateKernel f f₁ (h c) H*(trueFrame (h c))ᵀ))) c at hD
  rw [trace_left_frame] at hD
  exact hD

#print axioms cfc_affine_hasDeriv_in_fixed_frame
#print axioms actual_trace_cfc_eigen_sum
#print axioms cfc_affine_trace_first
#print axioms cfc_affine_weighted_trace_hasDeriv
end SAQG.Full.Dynamics.Section16SecondTrace


/-! Equation (pole:divided) of the pinned SAQG §16 (line 4674): the true
smooth second trace derivative of the loaded rank-one matrix. All
positions and strengths are the actual measured loadedPort values.
Repeated levels and zero overlaps are allowed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
open scoped Matrix Matrix.Norms.L2Operator Topology
open Filter Set Matrix MeasureTheory SAQG.Quantum
namespace SAQG.Full.Dynamics.Section16SecondTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

noncomputable def loadedFunctionalTrace (S : SpectralPort ι) (φ : ℝ → ℝ) (c : ℝ) : ℝ :=
  trace (cfc φ (loadedSquaredMass S c))

noncomputable def loadedFunctionalFirst (S : SpectralPort ι) (φ₁ : ℝ → ℝ) (c : ℝ) : ℝ :=
  trace (vecMulVec (spectralColumn S) (spectralColumn S)*cfc φ₁ (loadedSquaredMass S c))

theorem loadedSquaredMass_isHermitian (S : SpectralPort ι) (c : ℝ) :
    (loadedSquaredMass S c).IsHermitian := by
  let v := spectralColumn S
  have hV : (vecMulVec v v).IsHermitian := by
    change (vecMulVec v v)ᴴ=vecMulVec v v
    rw [conjTranspose_eq_transpose_of_trivial,transpose_vecMulVec]
  exact (isHermitian_diagonal (fun i => S.mass i^2)).add (hV.smul (IsSelfAdjoint.all c))

theorem loadedFunctionalTrace_real_spectrum (S : SpectralPort ι) (φ : ℝ → ℝ) (c : ℝ)
    (hc : 0≤c) :
    loadedFunctionalTrace S φ c=∑ i, φ ((loadedPort S c hc).mass i) :=
  actual_trace_cfc_eigen_sum (loaded_posDef S c hc).isHermitian φ

theorem loadedFunctionalTrace_hasDerivAt (S : SpectralPort ι) (φ φ₁ : ℝ → ℝ)
    (hφ : ∀ x, HasDerivAt φ (φ₁ x) x) (c : ℝ) :
    HasDerivAt (loadedFunctionalTrace S φ) (loadedFunctionalFirst S φ₁ c) c :=
  cfc_affine_trace_first φ φ₁ (diagonal (fun i => S.mass i^2))
    (vecMulVec (spectralColumn S) (spectralColumn S)) c hφ (loadedSquaredMass_isHermitian S)

private theorem dividedKernel_swap (f f₁ : ℝ → ℝ) (x y : ℝ) :
    dividedKernel f f₁ y x=dividedKernel f f₁ x y := by
  classical
  by_cases he : x=y
  · subst y
    rfl
  · simp only [dividedKernel,if_neg he,if_neg (Ne.symm he)]
    field_simp [sub_ne_zero.mpr he,sub_ne_zero.mpr (Ne.symm he)]
    <;> ring

private theorem coefficient_rank_one (S : SpectralPort ι) (f f₁ : ℝ → ℝ) (c : ℝ) (hc : 0≤c) :
    let V := vecMulVec (spectralColumn S) (spectralColumn S)
    let P := loadedPort S c hc
    let hA := (loaded_posDef S c hc).isHermitian
    trace (((trueFrame hA)ᵀ*V*trueFrame hA)*spectralRateKernel f f₁ hA V)=
      ∑ i, ∑ j, P.p i*P.p j*dividedKernel f f₁ (P.mass i) (P.mass j) := by
  dsimp only
  let v := spectralColumn S
  let V := vecMulVec v v
  let P := loadedPort S c hc
  let hA := (loaded_posDef S c hc).isHermitian
  let U := trueFrame hA
  let w := Uᵀ *ᵥ v
  have hFrame : Uᵀ*V*U=vecMulVec w w := rank_one_in_frame U v
  change trace ((Uᵀ*V*U)*spectralRateKernel f f₁ hA V)=
    ∑ i, ∑ j, P.p i*P.p j*dividedKernel f f₁ (P.mass i) (P.mass j)
  have hK : spectralRateKernel f f₁ hA V=(fun i j =>
      (vecMulVec w w) i j*dividedKernel f f₁ (P.mass i) (P.mass j)) := by
    ext i j
    change ((Uᵀ*V*U) i j)*dividedKernel f f₁ (P.mass i) (P.mass j)=_
    rw [hFrame]
  rw [hFrame,hK]
  unfold trace diag
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.vecMulVec_apply]
  rw [dividedKernel_swap f f₁ (P.mass i) (P.mass j)]
  change w i*w j*(w j*w i*dividedKernel f f₁ (P.mass i) (P.mass j))=
    (w i)^2*(w j)^2*dividedKernel f f₁ (P.mass i) (P.mass j)
  ring

/-- The exact regular second trace identity, in the paper's ordered
loaded weights and segment integrals, valid also at true repeated
eigenvalues and at inactive port levels. -/
theorem loadedFunctionalTrace_second_hasDerivAt (S : SpectralPort ι)
    (φ φ₁ φ₂ : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (φ₁ x) x)
    (hφ₁ : ∀ x, HasDerivAt φ₁ (φ₂ x) x) (hφ₂ : Continuous φ₂)
    (c : ℝ) (hc : 0≤c) :
    let P := loadedPort S c hc
    HasDerivAt (fun d : ℝ => deriv (loadedFunctionalTrace S φ) d)
      (∑ i, ∑ j, P.p i*P.p j*
        ∫ θ in (0:ℝ)..1, φ₂ ((1-θ)*P.mass i+θ*P.mass j)) c := by
  dsimp only
  let P := loadedPort S c hc
  let hA := (loaded_posDef S c hc).isHermitian
  let V := vecMulVec (spectralColumn S) (spectralColumn S)
  have hd (d : ℝ) : deriv (loadedFunctionalTrace S φ) d=loadedFunctionalFirst S φ₁ d :=
    (loadedFunctionalTrace_hasDerivAt S φ φ₁ hφ d).deriv
  simp_rw [hd]
  have hW := cfc_affine_weighted_trace_hasDeriv φ₁ φ₂
    (diagonal (fun i => S.mass i^2)) V V c hφ₁ (loadedSquaredMass_isHermitian S)
  change HasDerivAt (loadedFunctionalFirst S φ₁)
    (trace (((trueFrame hA)ᵀ*V*trueFrame hA)*spectralRateKernel φ₁ φ₂ hA V)) c at hW
  rw [show trace (((trueFrame hA)ᵀ*V*trueFrame hA)*spectralRateKernel φ₁ φ₂ hA V)=
    ∑ i, ∑ j, P.p i*P.p j*dividedKernel φ₁ φ₂ (P.mass i) (P.mass j) from
      coefficient_rank_one S φ₁ φ₂ c hc] at hW
  simp_rw [dividedKernel_eq_segment φ₁ φ₂ hφ₁ hφ₂] at hW
  exact hW

#print axioms loadedSquaredMass_isHermitian
#print axioms loadedFunctionalTrace_real_spectrum
#print axioms loadedFunctionalTrace_hasDerivAt
#print axioms loadedFunctionalTrace_second_hasDerivAt
end SAQG.Full.Dynamics.Section16SecondTrace
