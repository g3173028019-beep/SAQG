import Dynamics.ShearMatrixLogSpectral
import Dynamics.ShearAffinePairResolvent
import Mathlib.Analysis.Complex.RealDeriv

/-! §15.5: actual complex Hermitian trace derivatives, with the
moving eigenbasis only a fixed evaluation frame for each loaded H.
The second result has the same affine pair resolvent as the actual
moving responses; this ties their common static value to the guide
trace Hessian rather than just assigning it independently. -/
namespace SAQG.Full.Dynamics
open Unitary
open Matrix ContinuousLinearMap MeasureTheory Filter Set
open scoped ComplexOrder Topology Matrix.Norms.L2Operator BigOperators Interval
noncomputable section
set_option maxHeartbeats 910000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
private theorem source_trace_conjugation (U : unitary (@AffinePairMat ι)) (A : @AffinePairMat ι) :
    Matrix.trace (conjStarAlgAut ℂ _ U A)=Matrix.trace A := by
  rw [conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]

omit [Nonempty ι] in
private theorem source_log_trace_conjugation (U : unitary (@AffinePairMat ι)) (A : @AffinePairMat ι) :
    shearTraceLog (conjStarAlgAut ℂ _ U A)=shearTraceLog A := by
  unfold shearTraceLog
  rw [shear_matrix_log_exact_conjugation,←map_mul,source_trace_conjugation]

omit [Nonempty ι] in
private theorem source_weighted_log_trace_conjugation (U : unitary (@AffinePairMat ι))
    (A H : @AffinePairMat ι) :
    let C := conjStarAlgAut ℂ (@AffinePairMat ι) U
    Matrix.trace ((C A)*(shearIntegrableMatrixLog (C H)+1))=
      Matrix.trace (A*(shearIntegrableMatrixLog H+1)) := by
  intro C
  conv_lhs => rw [shear_matrix_log_exact_conjugation,←map_one C,←map_add,←map_mul]
  exact source_trace_conjugation U (A*(shearIntegrableMatrixLog H+1))

theorem affine_positive_trace_hlogh_first (H A : @AffinePairMat ι) (D : H.PosDef) :
    HasDerivAt (fun d : ℝ=>(shearTraceLog (H+d•A)).re)
      (Matrix.trace (A*(shearIntegrableMatrixLog H+1))).re 0 := by
  let Y := D.isHermitian
  let l := Y.eigenvalues
  let U := Y.eigenvectorUnitary
  let C := conjStarAlgAut ℂ (@AffinePairMat ι) U
  let X := shearLoadedDiagonal l
  have E : H=C X := Y.spectral_theorem
  obtain ⟨k,_,K⟩ := Finset.exists_min_image Finset.univ l Finset.univ_nonempty
  have L (i : ι) : l k≤l i := K i (Finset.mem_univ _)
  have G : 0<l k := D.eigenvalues_pos k
  have B : ‖X-shearLoadedDiagonal l‖<l k/2 := by
    change ‖X-X‖<l k/2
    rw [sub_self,norm_zero]
    positivity
  have F := actual_trace_log_first_direction_local l (l k) G L X (C.symm A) B
  have W (d : ℂ) : shearTraceLog (H+d•A)=shearTraceLog (X+d•C.symm A) := by
    have J : shearTraceLog (C (X+d•C.symm A))=shearTraceLog (X+d•C.symm A) :=
      source_log_trace_conjugation U (X+d•C.symm A)
    rw [map_add,map_smul,C.apply_symm_apply,←E] at J
    exact J
  have T : Matrix.trace (A*(shearIntegrableMatrixLog H+1))=
      Matrix.trace (C.symm A*(shearIntegrableMatrixLog X+1)) := by
    have J : Matrix.trace ((C (C.symm A))*(shearIntegrableMatrixLog (C X)+1))=
        Matrix.trace (C.symm A*(shearIntegrableMatrixLog X+1)) :=
      source_weighted_log_trace_conjugation U (C.symm A) X
    rw [C.apply_symm_apply,←E] at J
    exact J
  have F' : HasDerivAt (fun d : ℂ=>shearTraceLog (H+d•A))
      (Matrix.trace (A*(shearIntegrableMatrixLog H+1))) ((0:ℝ):ℂ) := by
    simp only [W,T,Complex.ofReal_zero]
    exact F
  exact F'.real_of_complex (z:=0)

private theorem affine_log_direction_mix_flip (a b : ℝ) (A : 0<a) (B : 0<b) :
    (∫ u in (0:ℝ)..1,(mix u a b)⁻¹) = ∫ u in (0:ℝ)..1,(mix u b a)⁻¹ := by
  rw [←actual_matrix_log_divided_scalar _ _ A B,←actual_matrix_log_divided_scalar _ _ B A]
  apply integral_congr_ae
  exact .of_forall fun _=>mul_comm _ _

omit [Nonempty ι] in
private theorem affine_log_derivative_trace_is_pair (H A B : @AffinePairMat ι) (D : H.PosDef)
    (k : ι) (L : ∀ i,D.isHermitian.eigenvalues k≤D.isHermitian.eigenvalues i) :
    let Y := D.isHermitian
    let l := Y.eigenvalues
    let C := conjStarAlgAut ℂ (@AffinePairMat ι) Y.eigenvectorUnitary
    let X := shearLoadedDiagonal l
    let J := ∫ t in Ioi (0:ℝ),shearLogIntegrandLinear X t
    (Matrix.trace (C.symm A*(J (C.symm B)))).re=
      ∫ ξ,affinePairWork H A B ξ 0 1 ∂parameterMeasure := by
  intro Y l C X J
  have L0 (i : ι) : 0<l i := D.eigenvalues_pos i
  let f := fun i j (u : ℝ)=>((C.symm A) i j*(C.symm B) j i).re*(mix u (l i) (l j))⁻¹
  have I (i j : ι) : IntervalIntegrable (f i j) volume 0 1 := by
    have C : Continuous (fun t=>mix t (l i) (l j)) := by unfold mix; fun_prop
    exact (continuousOn_const.mul (C.continuousOn.inv₀ (fun u U=>(mix_pos _ _ _ (L0 i) (L0 j) U).ne'))).intervalIntegrable_of_Icc zero_le_one
  have P : (fun ξ=>affinePairWork H A B ξ 0 1)=ᵐ[parameterMeasure] fun ξ=>∑ i,∑ j,f i j ξ := by
    filter_upwards [parameter_ae] with u U
    simpa only [f,pow_one,add_zero] using
      affine_pair_work_actual_frame H A B D u 0 ⟨U.1.le,U.2.le⟩ le_rfl 1
  rw [integral_congr_ae P,parameterMeasure,←intervalIntegral.integral_of_le zero_le_one]
  have SI (i : ι) : IntervalIntegrable (fun u=>∑ j,f i j u) volume 0 1 := by
    have E : (∑ j,f i j)=(fun u=>∑ j,f i j u) := by
      funext u
      simp only [Finset.sum_apply]
    rw [←E]
    exact IntervalIntegrable.sum Finset.univ (fun j _=>I i j)
  rw [intervalIntegral.integral_finsetSum (s:=Finset.univ)
    (f:=fun i u=>∑ j,f i j u) (fun i _=>SI i)]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [intervalIntegral.integral_finsetSum (s:=Finset.univ) (f:=f i) (fun j _=>I i j)]
  refine Finset.sum_congr rfl fun j _=>?_
  unfold f J X
  rw [actual_integrated_matrix_log_direction_entry l (l k) (L0 k) L,
    affine_log_direction_mix_flip _ _ (L0 j) (L0 i),intervalIntegral.integral_const_mul]
  let r := ∫ u in (0:ℝ)..1,(mix u (l i) (l j))⁻¹
  let a := (C.symm A) i j
  let b := (C.symm B) j i
  change (a*(b*(r:ℂ))).re=(a*b).re*r
  rw [←mul_assoc]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

/-- The original affine mixed trace Hessian equals the static,
zero-momentum value of the very same physical loaded pair kernel. -/
theorem affine_positive_trace_log_hessian_is_static_response (H A B : @AffinePairMat ι)
    (D : H.PosDef) :
    HasDerivAt (fun d : ℝ=>(Matrix.trace (A*(shearIntegrableMatrixLog (H+d•B)+1))).re)
      (∫ ξ,affinePairWork H A B ξ 0 1 ∂parameterMeasure) 0 := by
  let Y := D.isHermitian
  let l := Y.eigenvalues
  let U := Y.eigenvectorUnitary
  let C := conjStarAlgAut ℂ (@AffinePairMat ι) U
  let X := shearLoadedDiagonal l
  let J := ∫ t in Ioi (0:ℝ),shearLogIntegrandLinear X t
  have E : H=C X := Y.spectral_theorem
  obtain ⟨k,_,K⟩ := Finset.exists_min_image Finset.univ l Finset.univ_nonempty
  have L (i : ι) : l k≤l i := K i (Finset.mem_univ _)
  have G : 0<l k := D.eigenvalues_pos k
  have V : HasDerivAt (fun d : ℂ=>X+d•C.symm B) (C.symm B) 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℂ)).smul_const (C.symm B)).const_add X)
  have F : HasDerivAt (fun d : ℂ=>shearIntegrableMatrixLog (X+d•C.symm B)) (J (C.symm B)) 0 :=
    (actual_noncommuting_matrix_log_frechet l (l k) G L).comp_hasDerivAt_of_eq (0:ℂ) V (by simp only [X,zero_smul,add_zero])
  have U' := (shearTraceCLM (ι:=ι)).hasFDerivAt.comp_hasDerivAt (0:ℂ) ((F.add_const 1).const_mul (C.symm A))
  have T (d : ℂ) : Matrix.trace (A*(shearIntegrableMatrixLog (H+d•B)+1))=
      Matrix.trace (C.symm A*(shearIntegrableMatrixLog (X+d•C.symm B)+1)) := by
    have J : Matrix.trace (C (C.symm A)*(shearIntegrableMatrixLog (C (X+d•C.symm B))+1))=
        Matrix.trace (C.symm A*(shearIntegrableMatrixLog (X+d•C.symm B)+1)) :=
      source_weighted_log_trace_conjugation U (C.symm A) (X+d•C.symm B)
    rw [map_add,map_smul,C.apply_symm_apply,C.apply_symm_apply,←E] at J
    exact J
  have U'' : HasDerivAt (fun d : ℂ=>Matrix.trace (A*(shearIntegrableMatrixLog (H+d•B)+1)))
      (Matrix.trace (C.symm A*(J (C.symm B)))) ((0:ℝ):ℂ) := by
    simp only [T,Complex.ofReal_zero]
    exact U'
  rw [←affine_log_derivative_trace_is_pair H A B D k L]
  exact U''.real_of_complex (z:=0)

#print axioms affine_positive_trace_hlogh_first
#print axioms affine_positive_trace_log_hessian_is_static_response
end
end SAQG.Full.Dynamics
