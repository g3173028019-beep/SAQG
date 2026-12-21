import Dynamics.MovingShearPositiveIntercept
import Dynamics.MovingShearSpecimen
import Dynamics.MovingShearGapChart
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Dynamics.OrderZeroChain
import Dynamics.LoadedPair
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Dynamics.MovingShearOpticalAbel
import Dynamics.MovingShearSpecimenOptical
import Dynamics.MovingShearRationalPoles


/- Exact hoisted proof source: MovingShearPositiveVisible.lean; SHA256 bbbdc731d4bee35021b9d3cd84cd581b1e2ddc55b63a53d059acf5535c76b6b2 -/


/-! §30.3: after the true positive-intercept downdate, each unloaded
eigenmode carries strictly positive weight. A first-order body with
exactly those masses and both required dressed weights is constructed
from the literal pole weights, not supplied as a fitted surrogate. -/
namespace SAQG.Full.Dynamics.MovingShearPositiveVisible
open SAQG.Quantum Matrix Set WithLp SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.MovingShearSpecimen SAQG.Full.Dynamics.MovingShearPositiveIntercept
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000

private theorem undark_eigenvector (d v z : Fin 2 → ℝ) (x lam : ℝ)
    (hd : d 0 ≠ d 1) (h0 : v 0≠0) (h1 : v 1≠0)
    (hz : z≠0) (he : unloadedBefore d v x *ᵥ z=lam • z) : v ⬝ᵥ z≠0 := by
  intro h
  rw [unloadedBefore,sub_mulVec,smul_mulVec,vecMulVec_mulVec,h,op_smul_eq_smul,zero_smul,smul_zero,sub_zero] at he
  have hj (j : Fin 2) : (d j-lam)*z j=0 := by
    have H := congrFun he j
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at H
    linear_combination H
  have heq : v 0*z 0+v 1*z 1=0 := by simpa [dotProduct,Fin.sum_univ_two] using h
  have vanish0 (h : d 0≠lam) : z 0=0 := (mul_eq_zero.mp (hj 0)).resolve_left (sub_ne_zero.mpr h)
  have vanish1 (h : d 1≠lam) : z 1=0 := (mul_eq_zero.mp (hj 1)).resolve_left (sub_ne_zero.mpr h)
  have hBoth : z 0=0 ∧ z 1=0 := by
    by_cases E : d 0=lam
    · have H := vanish1 (fun h => hd (E.trans h.symm))
      rw [H,mul_zero,add_zero] at heq
      exact ⟨(mul_eq_zero.mp heq).resolve_left h0,H⟩
    · have H := vanish0 E
      rw [H,mul_zero,zero_add] at heq
      exact ⟨H,(mul_eq_zero.mp heq).resolve_left h1⟩
  apply hz
  funext j
  fin_cases j
  · exact hBoth.1
  · exact hBoth.2

private theorem first_order_two_visible (m : Fin 2 → ℝ) (hm : ∀ j, 0<m j)
    (w : ℝ) (hw : w∈Ioo (0:ℝ) 1) :
    ∃ S : SpectralPort (Fin 2), S.mass=m ∧ S.w 0=w ∧ S.w 1=1-w := by
  let g := fun p : ℝ => p^2+2*p*(1-p)*m 0/(m 0+m 1)
  have hC : Continuous g := by unfold g; fun_prop
  have h0 : g 0=0 := by simp [g]
  have h1 : g 1=1 := by simp [g]
  have hI : w∈g '' Icc (0:ℝ) 1 := by
    apply intermediate_value_Icc zero_le_one hC.continuousOn
    rw [h0,h1]
    exact Ioo_subset_Icc_self hw
  obtain ⟨p,hp,hpw⟩ := hI
  let S : SpectralPort (Fin 2) :=
    ⟨m,(fun i => Real.sqrt (if i=0 then p else 1-p)),hm,by
      rw [Fin.sum_univ_two]
      simp [Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2)]⟩
  have hW : S.w 0=w := by
    rw [← hpw]
    unfold SpectralPort.w
    rw [Fin.sum_univ_two]
    simp [S,SpectralPort.p,g,Real.sq_sqrt hp.1,Real.sq_sqrt (sub_nonneg.mpr hp.2)]
    field_simp [(hm 0).ne',(add_pos (hm 0) (hm 1)).ne']
    <;> ring
  have hBoth := S.w_unit
  rw [Fin.sum_univ_two,hW] at hBoth
  exact ⟨S,rfl,hW,by linarith⟩

theorem original_positive_intercept_actual_first_order_mass_and_weight
    (d v : Fin 2 → ℝ) (x : ℝ) (hd : ∀ i, 0<d i) (hx : 0≤x)
    (hD : d 0≠d 1) (hv : ∀ i, v i≠0) (hV : ∑ i,v i^2=1)
    (h : x*preparedInverse d v<1) :
    let A := unloadedBefore d v x
    let hA := (original_positive_intercept_preparation d v x hd hx h).1
    let U : Matrix (Fin 2) (Fin 2) ℝ := hA.isHermitian.eigenvectorUnitary
    let w := Uᵀ *ᵥ v
    ∃ S : SpectralPort (Fin 2), (∀ j, S.mass j^2=hA.isHermitian.eigenvalues j) ∧
      (∀ j, S.w j=w j^2) ∧ (∀ j, 0<S.w j) ∧ Function.Injective (baseGap S) := by
  intro A hA U w
  have hX : ∀ j, w j≠0 := by
    intro j
    let z : Fin 2 → ℝ := ⇑(hA.isHermitian.eigenvectorBasis j)
    have hZ : z≠0 :=
      (ofLp_eq_zero 2).ne.2 (hA.isHermitian.eigenvectorBasis.orthonormal.ne_zero j)
    have H := undark_eigenvector d v z x (hA.isHermitian.eigenvalues j)
      hD (hv 0) (hv 1) hZ (hA.isHermitian.mulVec_eigenvectorBasis j)
    have hi : w j=v ⬝ᵥ z := by
      unfold w U
      rw [Matrix.mulVec_transpose]
      unfold Matrix.vecMul dotProduct
      apply Finset.sum_congr rfl
      intro i hi
      change v i * (hA.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) i j = v i*z i
      exact congrArg (fun t : ℝ => v i*t) (hA.isHermitian.eigenvectorUnitary_apply i j)
    rwa [hi]
  have hNorm : ∑ j,w j^2=1 :=
    unit_support_column_roundtrip U (by
      rw [transpose_star_real]
      exact Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary) v hV
  have hLam : Function.Injective hA.isHermitian.eigenvalues := by
    have hN : hA.isHermitian.eigenvalues 0≠hA.isHermitian.eigenvalues 1 := by
      intro H
      let r := hA.isHermitian.eigenvalues 0
      have hU : U*Uᵀ=1 := by
        rw [transpose_star_real]
        exact Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
      have hDiag : Uᵀ*A*U=diagonal hA.isHermitian.eigenvalues :=
        support_orthonormal_diagonalization A hA
      have hR : diagonal hA.isHermitian.eigenvalues=r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [Matrix.smul_one_eq_diagonal]
        apply congr_arg diagonal
        funext j
        fin_cases j
        · rfl
        · exact H.symm
      have hA' : A=r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        calc
          A = U*(Uᵀ*A*U)*Uᵀ := by
            rw [← Matrix.mul_assoc U (Uᵀ*A) U,← Matrix.mul_assoc U Uᵀ A,hU,one_mul,
              Matrix.mul_assoc A U Uᵀ,hU,mul_one]
          _ = _ := by rw [hDiag,hR,Matrix.mul_smul,mul_one,Matrix.smul_mul,hU]
      let z : Fin 2 → ℝ := fun j => if j=0 then v 1 else -v 0
      have hZ : z≠0 := by
        intro h
        apply hv 1
        exact (by simpa [z] using congrFun h 0)
      have hzv : v ⬝ᵥ z=0 := by unfold z dotProduct; rw [Fin.sum_univ_two]; simp <;> ring
      have hEz : A *ᵥ z=r • z := by rw [hA',Matrix.smul_mulVec,Matrix.one_mulVec]
      exact undark_eigenvector d v z x r hD (hv 0) (hv 1) hZ hEz hzv
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hN hij)
    · exact False.elim (hN hij.symm)
    · rfl
  let m := fun j => Real.sqrt (hA.isHermitian.eigenvalues j)
  have hm (j : Fin 2) : 0<m j := Real.sqrt_pos.mpr (hA.eigenvalues_pos j)
  have hp (j : Fin 2) : 0<w j^2 := sq_pos_of_ne_zero (hX j)
  rw [Fin.sum_univ_two] at hNorm
  obtain ⟨S,hS,h0,h1⟩ := first_order_two_visible m hm (w 0^2)
    ⟨hp 0,by linarith [hp 1]⟩
  refine ⟨S,fun j => ?_,?_,?_,?_⟩
  · rw [hS]
    exact Real.sq_sqrt (hA.eigenvalues_pos j).le
  · intro j; fin_cases j
    · exact h0
    · change S.w 1=w 1^2
      linarith
  · intro j; fin_cases j
    · change 0<S.w 0
      rw [h0]; exact hp 0
    · change 0<S.w 1
      rw [show S.w 1=w 1^2 by linarith]; exact hp 1
  · intro i j hij
    apply hLam
    change S.mass i^2=S.mass j^2 at hij
    rw [hS] at hij
    simpa [m,Real.sq_sqrt (hA.eigenvalues_pos i).le,Real.sq_sqrt (hA.eigenvalues_pos j).le] using hij


/-- Reuse one genuine orthogonal signed eigenframe at every subsequent
load. No choice of measured spectrum is left after choosing the body. -/
theorem original_positive_intercept_same_loaded_family
    (d v : Fin 2 → ℝ) (x : ℝ) (hd : ∀ i, 0<d i) (hx : 0≤x)
    (hD : d 0≠d 1) (hv : ∀ i, v i≠0) (hV : ∑ i,v i^2=1)
    (h : x*preparedInverse d v<1) :
    ∃ S : SpectralPort (Fin 2), ∃ V : Matrix (Fin 2) (Fin 2) ℝ,
      Vᵀ*V=1 ∧ V*Vᵀ=1 ∧ Vᵀ *ᵥ v=spectralColumn S ∧
      (∀ i, 0<S.w i) ∧ Function.Injective (baseGap S) ∧ ∀ τ : ℝ,
      Vᵀ*(diagonal d+τ • vecMulVec v v)*V=loadedSquaredMass S (x+τ) := by
  let A := unloadedBefore d v x
  let hA := (original_positive_intercept_preparation d v x hd hx h).1
  let U : Matrix (Fin 2) (Fin 2) ℝ := hA.isHermitian.eigenvectorUnitary
  let w := Uᵀ *ᵥ v
  obtain ⟨S,hm,hw,hWp,hVis⟩ := original_positive_intercept_actual_first_order_mass_and_weight d v x hd hx hD hv hV h
  let z := fun i => if 0≤w i then (1:ℝ) else -1
  let Z : Matrix (Fin 2) (Fin 2) ℝ := diagonal z
  let V := U*Z
  have hZt : Zᵀ=Z := Matrix.diagonal_transpose _
  have hZ : Z*Z=1 := by
    unfold Z
    rw [Matrix.diagonal_mul_diagonal]
    change diagonal (fun i => z i*z i)=diagonal (fun _ => 1)
    apply congr_arg diagonal
    funext i
    unfold z
    split <;> norm_num
  have hU₁ : Uᵀ*U=1 := by
    rw [transpose_star_real]
    exact Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hU₂ : U*Uᵀ=1 := by
    rw [transpose_star_real]
    exact Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hVt : Vᵀ=Z*Uᵀ := by unfold V; rw [Matrix.transpose_mul,hZt]
  have hV₁ : Vᵀ*V=1 := by
    rw [hVt]
    unfold V
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ U Z,hU₁,Matrix.one_mul,hZ]
  have hV₂ : V*Vᵀ=1 := by
    rw [hVt]
    unfold V
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Z Z Uᵀ,hZ,Matrix.one_mul,hU₂]
  have hVv : Vᵀ *ᵥ v=spectralColumn S := by
    rw [hVt,← Matrix.mulVec_mulVec]
    ext i
    change (Z *ᵥ w) i=_
    unfold Z
    rw [Matrix.mulVec_diagonal]
    change z i*w i=Real.sqrt (S.w i)
    have hi : S.w i=w i^2 := hw i
    rw [hi,Real.sqrt_sq_eq_abs]
    unfold z
    split
    · rw [one_mul,abs_of_nonneg (by assumption)]
    · rw [neg_one_mul,abs_of_neg (lt_of_not_ge (by assumption))]
  have hDiag : Uᵀ*A*U=(diagonal fun i => S.mass i^2) := by
    rw [show (diagonal fun i => S.mass i^2)=diagonal hA.isHermitian.eigenvalues from congr_arg diagonal (funext hm)]
    exact support_orthonormal_diagonalization A hA
  have hAdiag : Vᵀ*A*V=diagonal (fun i => S.mass i^2) := by
    rw [hVt]
    unfold V
    calc
      Z*Uᵀ*A*(U*Z)=Z*(Uᵀ*A*U)*Z := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hDiag]
        unfold Z
        rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
        apply congr_arg diagonal
        funext i
        unfold z
        split <;> ring
  refine ⟨S,V,hV₁,hV₂,hVv,hWp,hVis,fun τ => ?_⟩
  have hShift : diagonal d+τ • vecMulVec v v=A+(x+τ) • vecMulVec v v := by
    unfold A unloadedBefore
    rw [add_smul,← add_assoc,sub_add_cancel]
  rw [hShift,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    hAdiag,rank_one_in_frame,hVv,loadedSquaredMass]

#print axioms original_positive_intercept_actual_first_order_mass_and_weight
#print axioms original_positive_intercept_same_loaded_family
end
end SAQG.Full.Dynamics.MovingShearPositiveVisible

/- Exact hoisted proof source: MovingShearPositiveCalibration.lean; SHA256 ecacd7862ee50e61500afa8ffc7f25168e1ee4886c0e9f1a70db7e8ce39d180b -/


/-! Source 8191–8204: the realized positive-intercept body has exactly
the original static compliance ordinate. The proof transports a
genuine linear solve of the actual loaded matrix, not a fitted number. -/
namespace SAQG.Full.Dynamics.MovingShearPositiveCalibration
open SAQG.Quantum Matrix SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.MovingShearCentred
open SAQG.Full.Dynamics.MovingShearPositiveIntercept SAQG.Full.Dynamics.MovingShearPositiveVisible
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000

private theorem actual_loaded_inverse_transport (S : SpectralPort (Fin 2)) (d v : Fin 2 → ℝ)
    (x : ℝ) (hx : 0≤x) (hd : ∀ i, 0<d i) (V : Matrix (Fin 2) (Fin 2) ℝ)
    (hVV : V*Vᵀ=1) (hVv : Vᵀ *ᵥ v=spectralColumn S)
    (hLoad : Vᵀ*(diagonal d)*V=loadedSquaredMass S x) :
    ∑ i, (loadedPort S x hx).p i/(loadedPort S x hx).mass i = preparedInverse d v := by
  let t := fun i => v i/d i
  let y := Vᵀ *ᵥ t
  let e := spectralColumn S
  let D := loadedSquaredMass S x
  let μ := (loadedPort S x hx).mass
  let U : Matrix (Fin 2) (Fin 2) ℝ := (loaded_posDef S x hx).isHermitian.eigenvectorUnitary
  have ht : diagonal d *ᵥ t=v := by
    ext i
    rw [mulVec_diagonal]
    unfold t
    field_simp [(hd i).ne']
  have hD : D *ᵥ y=e := by
    have hYV : V *ᵥ (Vᵀ *ᵥ t)=t := by rw [mulVec_mulVec,hVV,one_mulVec]
    unfold D y e
    rw [← hLoad,← mulVec_mulVec,← mulVec_mulVec,hYV,ht,hVv]
  have hU : U*Uᵀ=1 := by
    rw [transpose_star_real]
    exact Unitary.coe_mul_star_self (loaded_posDef S x hx).isHermitian.eigenvectorUnitary
  have hDiag : Uᵀ*D=diagonal μ*Uᵀ := by
    have hB : Uᵀ*D*U=diagonal μ := support_orthonormal_diagonalization D (loaded_posDef S x hx)
    rw [← hB,Matrix.mul_assoc _ U Uᵀ,hU,mul_one]
  have hY (i : Fin 2) : frameCoord S x hx y i=frameCoord S x hx e i/μ i := by
    apply (eq_div_iff ((loadedPort S x hx).positive i).ne').2
    have H : Uᵀ *ᵥ e=diagonal μ *ᵥ (Uᵀ *ᵥ y) := by
      rw [← hD,mulVec_mulVec,hDiag,← mulVec_mulVec]
    change (Uᵀ *ᵥ y) i*μ i=(Uᵀ *ᵥ e) i
    rw [H,mulVec_diagonal,mul_comm]
  have hDot : e ⬝ᵥ y = preparedInverse d v := by
    have hv : e=Vᵀ *ᵥ v := hVv.symm
    rw [hv,show y=Vᵀ *ᵥ t from rfl,Matrix.dotProduct_transpose_mulVec,
      Matrix.mulVec_mulVec,hVV,Matrix.one_mulVec]
    unfold dotProduct preparedInverse t
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← hDot,← frameCoord_dot S x hx e y]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [hY]
  have hb : (frameCoord S x hx e i)^2=(loadedPort S x hx).p i :=
    centred_port_sq S x hx i
  rw [← hb]
  ring

theorem original_positive_preparation_with_actual_compliance (d v : Fin 2 → ℝ)
    (x : ℝ) (hd : ∀ i, 0<d i) (hx : 0≤x)
    (hD : d 0≠d 1) (hv : ∀ i, v i≠0) (hV : ∑ i,v i^2=1)
    (h : x*preparedInverse d v<1) :
    ∃ S : SpectralPort (Fin 2), ∃ V : Matrix (Fin 2) (Fin 2) ℝ,
    Vᵀ*V=1 ∧ V*Vᵀ=1 ∧ Vᵀ *ᵥ v=spectralColumn S ∧ (∀ i, 0<S.w i) ∧
    Function.Injective (baseGap S) ∧
    (∀ τ : ℝ, Vᵀ*(diagonal d+τ • vecMulVec v v)*V=loadedSquaredMass S (x+τ)) ∧
    (S.T 0)⁻¹+x=(preparedInverse d v)⁻¹ := by
  obtain ⟨S,V,hV₁,hV₂,hVv,hP,hVis,hLoad⟩ :=
    original_positive_intercept_same_loaded_family d v x hd hx hD hv hV h
  refine ⟨S,V,hV₁,hV₂,hVv,hP,hVis,hLoad,?_⟩
  have hAt : Vᵀ*(diagonal d)*V=loadedSquaredMass S x := by simpa using hLoad 0
  have hStatic := actual_loaded_inverse_transport S d v x hx hd V hV₂ hVv hAt
  rw [← original_loaded_static_inverse_at_intercept S x hx,hStatic]


/-- Original equal-weight positive-intercept preparation, with the
actual unchanged compliance ordinate and entire shifted loaded family. -/
theorem original_positive_specimen_unchanged (m Δ x : ℝ) (hm : 0<m) (hΔ : 0<Δ) (hx : 0<x)
    (hCap : x<(1/(2*m^2)+1/(2*(m^2+Δ)))⁻¹) :
    let d : Fin 2 → ℝ := fun i => if i=0 then m^2 else m^2+Δ
    let v : Fin 2 → ℝ := fun _ => Real.sqrt (1/2)
    ∃ S : SpectralPort (Fin 2), ∃ V : Matrix (Fin 2) (Fin 2) ℝ,
      Vᵀ*V=1 ∧ V*Vᵀ=1 ∧ Vᵀ *ᵥ v=spectralColumn S ∧ (∀ i, 0<S.w i) ∧
      Function.Injective (baseGap S) ∧
      (∀ τ : ℝ, Vᵀ*(diagonal d+τ • vecMulVec v v)*V=loadedSquaredMass S (x+τ)) ∧
      (S.T 0)⁻¹+x=(1/(2*m^2)+1/(2*(m^2+Δ)))⁻¹ := by
  intro d v
  have hd (i : Fin 2) : 0<d i := by unfold d; split <;> positivity
  have hdI : d 0≠d 1 := by
    change m^2≠m^2+Δ
    linarith
  have hv (i : Fin 2) : v i≠0 := by unfold v; positivity
  have hvSum : ∑ i,v i^2=1 := by
    rw [Fin.sum_univ_two]
    unfold v
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤1/2)]
    norm_num
  have hC : preparedInverse d v=1/(2*m^2)+1/(2*(m^2+Δ)) := by
    unfold preparedInverse
    rw [Fin.sum_univ_two]
    simp [d,v,Real.sq_sqrt (by norm_num : (0:ℝ)≤1/2)]
    field_simp [(sq_pos_of_pos hm).ne',(show 0<m^2+Δ by positivity).ne'] <;> ring
  have hc : 0<preparedInverse d v := by rw [hC]; positivity
  have hP : x*preparedInverse d v<1 := by
    have H := (lt_div_iff₀ hc).1 (show x<1/preparedInverse d v from by rw [one_div,hC]; exact hCap)
    exact H
  obtain ⟨S,V,h1,h2,h3,h4,h5,h6,h7⟩ :=
    original_positive_preparation_with_actual_compliance d v x hd hx.le hdI hv hvSum hP
  rw [hC] at h7
  exact ⟨S,V,h1,h2,h3,h4,h5,h6,h7⟩

#print axioms original_positive_preparation_with_actual_compliance
#print axioms original_positive_specimen_unchanged
end
end SAQG.Full.Dynamics.MovingShearPositiveCalibration

/- Exact hoisted proof source: MovingShearReturnJets.lean; SHA256 28177afaec78538934917784c431219778db438bc40b6ab15b158fd33378c56b -/


/-! §30.2: all ordinary derivatives of the exact reconstructed return
are positive below the nearest higher visible pole. -/
namespace SAQG.Full.Dynamics.MovingShearReturnJets
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.MovingShearCentred SAQG.Full.Dynamics.MovingShearGapChart
open SAQG.Release.MeasuredFirstBranch Set Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def returnJet (S : SpectralPort ι) (x : ℝ) (hx : 0≤x) (n : ℕ) (h : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase (firstIndex S x hx),
    ((n.factorial:ℝ)*(loadedPort S x hx).p i)/((loadedPort S x hx).mass i-lowest S x-h)^(n+1)

theorem original_higher_return_jet_step (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x : ℝ) (hx : 0≤x) (n : ℕ) (h : ℝ) (hh : h<gapAt S B x hx) :
    HasDerivAt (returnJet S x hx n) (returnJet S x hx (n+1) h) h := by
  unfold returnJet
  apply HasDerivAt.fun_sum
  intro i hi
  let d := (loadedPort S x hx).mass i-lowest S x
  let p := (loadedPort S x hx).p i
  have hp : 0<d-h := return_denom_pos S B x hx hh i (Finset.mem_erase.mp hi).1
  have H := (hasDerivAt_const h ((n.factorial:ℝ)*p)).div
    (((hasDerivAt_id h).const_sub d).pow (n+1)) (pow_ne_zero _ hp.ne')
  change HasDerivAt ((fun _ : ℝ => (n.factorial:ℝ)*p) / fun t => (d-id t)^(n+1))
    (((n+1).factorial:ℝ)*p/(d-h)^(n+1+1)) h
  convert H using 1
  rw [Nat.factorial_succ]
  simp only [Pi.pow_apply,id_eq,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add,Nat.cast_one,zero_mul,mul_neg_one,zero_sub,neg_neg]
  simp only [pow_succ (d-h) (n+1),pow_succ (d-h) n]
  field_simp [hp.ne']
  <;> ring

theorem original_higher_return_iterated_derivatives (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x : ℝ) (hx : 0≤x) (n : ℕ) :
    EqOn (iteratedDeriv n (higherReturn S x hx)) (returnJet S x hx n) (Iio (gapAt S B x hx)) := by
  induction n with
  | zero =>
    intro h _
    simp [higherReturn,returnJet]
  | succ n ih =>
    intro h hh
    rw [iteratedDeriv_succ]
    have H := original_higher_return_jet_step S B x hx n h hh
    have hEv : iteratedDeriv n (higherReturn S x hx) =ᶠ[𝓝 h] returnJet S x hx n :=
      (show ∀ᶠ y in 𝓝 h, y∈Iio (gapAt S B x hx) from Iio_mem_nhds (show h<gapAt S B x hx from hh)).mono
        fun y hy => ih hy
    exact (H.congr_of_eventuallyEq hEv).deriv

theorem original_higher_return_all_derivatives_positive (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x : ℝ) (hx : 0≤x) (hw : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S)) (n : ℕ)
    {h : ℝ} (hh : h<gapAt S B x hx) :
    0 < iteratedDeriv n (higherReturn S x hx) h := by
  rw [original_higher_return_iterated_derivatives S B x hx n hh]
  unfold returnJet
  have H (i : ι) (hi : i∈Finset.univ.erase (firstIndex S x hx)) :
      0<((n.factorial:ℝ)*(loadedPort S x hx).p i)/((loadedPort S x hx).mass i-lowest S x-h)^(n+1) :=
    div_pos (mul_pos (by exact_mod_cast Nat.factorial_pos n) (intercept_projector_positive S x hx hw hd i))
      (pow_pos (return_denom_pos S B x hx hh i (Finset.mem_erase.mp hi).1) _)
  let j := secondIndex S B x hx
  have hj : j∈Finset.univ.erase (firstIndex S x hx) :=
    Finset.mem_erase.mpr ⟨(secondIndex_spec S B x hx).1,Finset.mem_univ _⟩
  exact Finset.sum_pos' (fun i hi => (H i hi).le) ⟨j,hj,H j hj⟩

#print axioms original_higher_return_jet_step
#print axioms original_higher_return_iterated_derivatives
#print axioms original_higher_return_all_derivatives_positive
end
end SAQG.Full.Dynamics.MovingShearReturnJets

/- Exact hoisted proof source: MovingShearTuning.lean; SHA256 a313c245382458663043f1fa64c8d3dd4ca1b2cfba3715da01ccb67078b899a7 -/


/-! §30.3 (8210–8231): uniform (not merely pointwise) common static
bubble bounds, the exact normalized J charge, and narrow-width
detuning and nominal Planck-scale inequalities. -/
namespace SAQG.Full.Dynamics.MovingShearTuning
open SAQG.Quantum MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1050000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

private theorem guideF_bounded_by_support (S : SpectralPort ι) (L U l : ℝ)
    (hL : 0<L) (hl : 0≤l) (hG : ∀ i, L≤S.mass i^2 ∧ S.mass i^2≤U) :
    l+L≤guideF S.dynamics l ∧ guideF S.dynamics l≤l+U := by
  have hM (i : ι) : 0<l+S.mass i^2 := by have := S.positive i; positivity
  have hll : 0<l+L := by positivity
  have hData : ∃ i, 0<S.w i := by
    by_contra! h
    have hz (i : ι) : S.w i=0 := le_antisymm (h i) (S.w_nonneg i)
    simpa [hz] using S.w_unit
  obtain ⟨i,_⟩ := hData
  have hU' : 0<l+U := hll.trans_le (by linarith [(hG i).1,(hG i).2])
  have hI : (l+U)⁻¹ ≤ S.T l ∧ S.T l ≤ (l+L)⁻¹ := by
    rw [S.exact_positive_decomposition l hl]
    constructor
    · rw [← one_mul ((l+U)⁻¹),← S.w_unit,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (hM j) (by linarith [(hG j).2])) (S.w_nonneg j)
    · rw [← one_mul ((l+L)⁻¹),← S.w_unit,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hll (by linarith [(hG j).1])) (S.w_nonneg j)
  have hp : 0<S.T l := (inv_pos.mpr hU').trans_le hI.1
  rw [guideF_matches S.dynamics l hl,S.dynamics_T]
  exact ⟨by simpa using inv_anti₀ hp hI.2,by simpa using inv_anti₀ (inv_pos.mpr hU') hI.1⟩

private theorem radialTail_exact (d : ℝ) (hd : 0<d) :
    (∫ l, ((l+d)^2)⁻¹ ∂ringTime) = d⁻¹ := by
  have H := plane_resolvent_square d hd
  rw [radial_square_integral (fun t : ℝ => ((t+d)^2)⁻¹)] at H
  exact mul_left_cancel₀ Real.pi_ne_zero H

private theorem radialTail_integ (d : ℝ) (hd : 0<d) :
    Integrable (fun l => ((l+d)^2)⁻¹) ringTime := by
  let f := fun t : ℝ => (t^2)⁻¹
  have Himage : (fun t : ℝ => t+d) '' Ioi 0 = Ioi d := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      change d < x+d
      linarith [show 0 < x from hx]
    · intro ht
      exact ⟨t-d, mem_Ioi.mpr (sub_pos.mpr (show d<t from ht)), by ring⟩
  have hf : IntegrableOn f (Ioi d) :=
    (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hd).congr_fun
      (fun t ht => by
        change t ^ (-2:ℝ) = (t^2)⁻¹
        rw [Real.rpow_neg (hd.trans (show d<t from ht)).le,Real.rpow_two]) measurableSet_Ioi
  have hD (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun t : ℝ => t+d) 1 (Ioi 0) t := by
    simpa using ((hasDerivAt_id t).add_const d).hasDerivWithinAt
  have HI := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hD
    (add_left_injective d).injOn f).1 (Himage.symm ▸ hf)
  change IntegrableOn (fun t => ((t+d)^2)⁻¹) (Ioi (0:ℝ))
  simpa [f] using HI

local instance : SFinite ringTime := by unfold ringTime; infer_instance

private theorem guideF_measurable (S : SpectralPort ι) : Measurable (guideF S.dynamics) := by
  have h : guideF S.dynamics = fun l => (S.moment 1 l)⁻¹ := by
    funext l; rw [guideF,S.dynamics_moment]
  rw [h]
  unfold SpectralPort.moment
  fun_prop

/-- A pointwise bound valid at every occupied load in the rectangle,
on the original common zero-frequency bubble. -/
theorem original_static_bubble_uniform (S : SpectralPort ι) (m Δ c : ℝ)
    (hm : 0<m) (hΔ : 0<Δ) (hc : c∈Icc 0 (2*Δ))
    (hG : ∀ i, m^2≤S.mass i^2 ∧ S.mass i^2≤m^2+Δ) :
    (m^2+3*Δ)⁻¹ ≤ literalComplianceRadial S.dynamics c 0 ∧
      literalComplianceRadial S.dynamics c 0 ≤ (m^2)⁻¹ := by
  let F := fun l => ((guideF S.dynamics l+c)^2)⁻¹
  have hM : Measurable F := by unfold F; exact ((guideF_measurable S).add_const c).pow_const 2 |>.inv
  have hL : 0<m^2 := by positivity
  have hU : 0<m^2+3*Δ := by positivity
  have hpair : ∀ᵐ l ∂ringTime, ((l+(m^2+3*Δ))^2)⁻¹ ≤ F l ∧ F l ≤ ((l+m^2)^2)⁻¹ := by
    filter_upwards [ringTime_ae] with l hl
    have hk := guideF_bounded_by_support S (m^2) (m^2+Δ) l hL hl.le hG
    have hpos : 0<l+m^2 := by positivity
    have h₁ : l+m^2≤guideF S.dynamics l+c := by linarith [hc.1,hk.1]
    have h₂ : guideF S.dynamics l+c≤l+(m^2+3*Δ) := by linarith [hc.2,hk.2]
    exact ⟨inv_anti₀ (pow_pos (hpos.trans_le h₁) 2) (pow_le_pow_left₀ (hpos.trans_le h₁).le h₂ 2),
      inv_anti₀ (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le h₁ 2)⟩
  have hI : Integrable F ringTime := by
    refine (radialTail_integ _ hL).mono' hM.aestronglyMeasurable ?_
    filter_upwards [hpair] with l h
    rw [Real.norm_of_nonneg (show 0≤F l from inv_nonneg.mpr (sq_nonneg _))]
    exact h.2
  have hLow := integral_mono_ae (radialTail_integ _ hU) hI (hpair.mono (fun _ h => h.1))
  have hHigh := integral_mono_ae hI (radialTail_integ _ hL) (hpair.mono (fun _ h => h.2))
  rw [radialTail_exact _ hU] at hLow
  rw [radialTail_exact _ hL] at hHigh
  rw [literalComplianceRadial]
  simp only [mul_zero,add_zero,integral_const,probReal_univ,one_smul]
  exact ⟨hLow,hHigh⟩

theorem original_tuning_actual_J_bounds (S : SpectralPort ι) (m Δ : ℝ)
    (hm : 0<m) (hΔ : 0<Δ) (hG : ∀ i, m^2≤S.mass i^2 ∧ S.mass i^2≤m^2+Δ) :
    Δ^2/(m^2+3*Δ) ≤ 8*Real.pi*guideWorkJ S.dynamics 0 Δ Δ ∧
    8*Real.pi*guideWorkJ S.dynamics 0 Δ Δ ≤ Δ^2/m^2 := by
  let μ := exposureMeasure Δ Δ
  let F := fun q : ℝ×ℝ => literalComplianceRadial S.dynamics (0+q.1+q.2) 0
  have hμ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hMeas : Measurable F := by
    have H : Measurable (fun p : (ℝ×ℝ)×ℝ => ((guideF S.dynamics p.2+(0+p.1.1+p.1.2))^2)⁻¹) := by
      have hf := guideF_measurable S
      fun_prop
    have hF : F=(fun q : ℝ×ℝ => ∫ l, ((guideF S.dynamics l+(0+q.1+q.2))^2)⁻¹ ∂ringTime) := by
      funext q
      unfold F literalComplianceRadial
      simp
    rw [hF]
    exact H.stronglyMeasurable.integral_prod_right'.measurable
  have H : ∀ᵐ q ∂μ, (m^2+3*Δ)⁻¹≤F q ∧ F q≤(m^2)⁻¹ := by
    filter_upwards [exposure_support_inner Δ Δ] with q hq
    exact original_static_bubble_uniform S m Δ (0+q.1+q.2) hm hΔ
      ⟨by linarith [hq.1.1,hq.2.1],by linarith [hq.1.2,hq.2.2]⟩ hG
  have hI : Integrable F μ := by
    refine (integrable_const (m^2)⁻¹).mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [H] with q hq
    rw [Real.norm_of_nonneg ((inv_nonneg.mpr (by positivity : 0≤m^2+3*Δ)).trans hq.1)]
    exact hq.2
  have hArea : μ.real univ=Δ^2 := by
    unfold μ exposureMeasure Measure.real
    rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply MeasurableSet.univ]
    simp only [univ_inter,Real.volume_Ioc,sub_zero,ENNReal.toReal_mul,ENNReal.toReal_ofReal hΔ.le,pow_two]
  have h1 := integral_mono_ae (integrable_const (m^2+3*Δ)⁻¹) hI (H.mono fun _ h => h.1)
  have h2 := integral_mono_ae hI (integrable_const (m^2)⁻¹) (H.mono fun _ h => h.2)
  rw [integral_const,hArea,smul_eq_mul,← div_eq_mul_inv] at h1 h2
  have hJ := literalCompliance_exposure_zero S.dynamics (m^2) 0 Δ Δ
    (by positivity) (S.dynamics_gap (m^2) (fun i => (hG i).1)) le_rfl hΔ.le hΔ.le
  change (∫ q, F q ∂μ)=_ at hJ
  rw [hJ] at h1 h2
  exact ⟨h1,h2⟩

#print axioms original_static_bubble_uniform
#print axioms original_tuning_actual_J_bounds
end
end SAQG.Full.Dynamics.MovingShearTuning

/- Exact hoisted proof source: MovingShearDetuning.lean; SHA256 56c184478f76cb12a12671630a7128584c12900ef35cd605ca69bf796294e594 -/


/-! Exact quantitative narrow-width detuning and Planck ratio from
the same finite measured guide-work bound. -/
namespace SAQG.Full.Dynamics.MovingShearDetuning
open SAQG.Quantum SAQG.Full.Dynamics.MovingShearTuning
noncomputable section
set_option maxHeartbeats 800000

theorem original_dimensionless_detuning (ε j : ℝ)
    (hε : 0<ε) (hl : (1+3*ε)⁻¹≤j) (hu : j≤1) :
    let f := 4/(2+Real.sqrt (4+ε))*(Real.sqrt j)⁻¹
    |f-1|≤(3/2)*ε ∧ 1≤j⁻¹ ∧ j⁻¹≤1+3*ε := by
  intro f
  let u := Real.sqrt (4+ε)
  let b := Real.sqrt j
  have he : 0<1+3*ε := by positivity
  have hj : 0<j := (inv_pos.mpr he).trans_le hl
  have hb : 0<b := Real.sqrt_pos.mpr hj
  have hU : u^2=4+ε := Real.sq_sqrt (by positivity)
  have hJ : b^2=j := Real.sq_sqrt hj.le
  have hu0 : 0≤u := Real.sqrt_nonneg _
  have h2 : 2≤u := by
    rw [← show Real.sqrt (4:ℝ)=2 by norm_num]
    exact Real.sqrt_le_sqrt (by linarith)
  have hU' : u≤2+ε/4 := by
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (show u+(2+ε/4)>0 by linarith)]
  have hb1 : b≤1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu
  have hjinv : 1≤j⁻¹ ∧ j⁻¹≤1+3*ε := ⟨by simpa using inv_anti₀ hj hu,
    by simpa using inv_anti₀ (inv_pos.mpr he) hl⟩
  have hBi : b⁻¹≤1+(3/2)*ε := by
    have hS : (b⁻¹)^2 ≤ 1+3*ε := by
      rw [inv_pow,hJ]; exact hjinv.2
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0<b⁻¹+(1+(3/2)*ε) by positivity)]
  have hbInv : 1≤b⁻¹ := by simpa using inv_anti₀ hb hb1
  have hd : 0<2+u := by positivity
  have hF : 0≤4/(2+u) := by positivity
  have hUpper : 4/(2+u)≤1 := (div_le_one hd).2 (by linarith)
  have hLower : 1-ε/16≤4/(2+u) := by
    have hf : (2+u)*(1-ε/16)≤4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) hε.le]
    exact (le_div_iff₀ hd).2 (by linarith only [hf])
  have hF1 : 1-ε/16≤f := hLower.trans (by
    change 4/(2+u)≤4/(2+u)*b⁻¹
    simpa using mul_le_mul_of_nonneg_left hbInv hF)
  have hF2 : f≤1+(3/2)*ε :=
    (mul_le_of_le_one_left (inv_nonneg.mpr hb.le) hUpper).trans hBi
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hjinv.1,hjinv.2⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem original_narrow_specimen_detuning_and_planck (S : SpectralPort ι) (M m Δ : ℝ)
    (hM : 0<M) (hm : 0<m) (hΔ : 0<Δ) (hG : ∀ i, m^2≤S.mass i^2 ∧ S.mass i^2≤m^2+Δ) :
    let J := guideWorkJ S.dynamics 0 Δ Δ
    let ε := Δ/m^2
    let G := (4*M*J)⁻¹
    let P := 8*Real.pi/(M*ε^2)
    0<J ∧
    |(Real.sqrt (4*m^2+Δ)-2*m)/Real.sqrt (Real.pi*J/2)-1|≤(3/2)*ε ∧
    P≤G*(4*m^2) ∧ G*(4*m^2)≤P*(1+3*ε) := by
  intro J ε G P
  let j := (8*Real.pi*J)*(m^2)/Δ^2
  let u := Real.sqrt (4+ε)
  have hε : 0<ε := by unfold ε; positivity
  have hm2 : 0<m^2 := by positivity
  have hΔ2 : 0<Δ^2 := by positivity
  have hLo : 0<m^2+3*Δ := by positivity
  obtain ⟨hA,hB⟩ := original_tuning_actual_J_bounds S m Δ hm hΔ hG
  change Δ^2/(m^2+3*Δ)≤8*Real.pi*J at hA
  change 8*Real.pi*J≤Δ^2/m^2 at hB
  have hJ : 0<J := by
    have hpos : 0<8*Real.pi*J := (div_pos hΔ2 hLo).trans_le hA
    exact pos_of_mul_pos_right hpos (by positivity)
  have hj : 0<j := by unfold j; positivity
  have hJLo : (1+3*ε)⁻¹≤j := by
    have hx : (1+3*ε)⁻¹=m^2/(m^2+3*Δ) := by unfold ε; field_simp [hm2.ne']
    rw [hx]
    have H := mul_le_mul_of_nonneg_right hA (show 0≤m^2/Δ^2 by positivity)
    have he : Δ^2/(m^2+3*Δ)*(m^2/Δ^2)=m^2/(m^2+3*Δ) := by
      field_simp [hΔ.ne',hLo.ne']
      <;> ring
    rw [he] at H
    simpa [j,div_eq_mul_inv,mul_assoc] using H
  have hJHi : j≤1 := by
    have H := mul_le_mul_of_nonneg_right hB (show 0≤m^2/Δ^2 by positivity)
    have he : Δ^2/m^2*(m^2/Δ^2)=1 := by
      field_simp [hm.ne',hΔ.ne']
    rw [he] at H
    simpa [j,div_eq_mul_inv,mul_assoc] using H
  obtain ⟨hDet,hInvL,hInvU⟩ := original_dimensionless_detuning ε j hε hJLo hJHi
  have hU : u^2=4+ε := Real.sq_sqrt (by positivity)
  have hu : 0<u := Real.sqrt_pos.mpr (by positivity)
  have hA' : Real.sqrt (4*m^2+Δ)=m*u := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hm.le hu.le)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,hU]
    unfold ε
    field_simp [hm2.ne']
  have hB' : Real.sqrt (Real.pi*J/2)=Δ/(4*m)*Real.sqrt j := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hj.le]
    unfold j
    field_simp [hm.ne',hΔ.ne']
    ring
  have hForm : (Real.sqrt (4*m^2+Δ)-2*m)/Real.sqrt (Real.pi*J/2) =
      4/(2+u)*(Real.sqrt j)⁻¹ := by
    rw [hA',hB']
    have hFac : (u-2)*(2+u)=ε := by linear_combination hU
    have hD : 0<2+u := by positivity
    have hSQ : 0<Real.sqrt j := Real.sqrt_pos.mpr hj
    field_simp [hm.ne',hΔ.ne',hD.ne',hSQ.ne']
    unfold ε at hFac
    field_simp [hm2.ne'] at hFac
    linear_combination hFac
  have hPlanck : G*(4*m^2)=P*j⁻¹ := by
    unfold G P j ε
    field_simp [hM.ne',hm.ne',hΔ.ne',hJ.ne',Real.pi_ne_zero]
  have hP : 0≤P := by unfold P; positivity
  rw [hForm,hPlanck]
  exact ⟨hJ,hDet,by simpa using mul_le_mul_of_nonneg_left hInvL hP,
    mul_le_mul_of_nonneg_left hInvU hP⟩


/-- At fixed measured positive J, the carrier squared grows as the
inverse squared relative spread, with the same explicit uniform error
factor. A monotonic detector response is not asserted. -/
theorem original_fixed_tension_carrier_scale (S : SpectralPort ι) (m Δ : ℝ)
    (hm : 0<m) (hΔ : 0<Δ) (hG : ∀ i, m^2≤S.mass i^2 ∧ S.mass i^2≤m^2+Δ) :
    let J := guideWorkJ S.dynamics 0 Δ Δ
    let ε := Δ/m^2
    8*Real.pi*J/ε^2≤m^2 ∧ m^2≤(1+3*ε)*(8*Real.pi*J/ε^2) := by
  intro J ε
  have hm2 : 0<m^2 := by positivity
  have hε : 0<ε := by unfold ε; positivity
  have hP : 0<m^2+3*Δ := by positivity
  obtain ⟨hL,hU⟩ := original_tuning_actual_J_bounds S m Δ hm hΔ hG
  change Δ^2/(m^2+3*Δ)≤8*Real.pi*J at hL
  change 8*Real.pi*J≤Δ^2/m^2 at hU
  have hNorm : m^2*ε^2=Δ^2/m^2 := by unfold ε; field_simp [hm2.ne'] <;> ring
  have hP' : (1+3*ε)*m^2=m^2+3*Δ := by unfold ε; field_simp [hm2.ne'] <;> ring
  refine ⟨(div_le_iff₀ (sq_pos_of_pos hε)).2 (by rw [hNorm]; exact hU),?_⟩
  have hb : m^2*(ε^2) ≤ (1+3*ε)*(8*Real.pi*J) := by
    rw [hNorm]
    have H := (div_le_iff₀ hP).1 hL
    apply (div_le_iff₀ hm2).2
    rw [mul_comm ((1+3*ε)*(8*Real.pi*J)) (m^2),← mul_assoc, mul_comm (m^2) (1+3*ε),hP']
    simpa only [mul_comm] using H
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (sq_pos_of_pos hε)).2 hb

#print axioms original_dimensionless_detuning
#print axioms original_narrow_specimen_detuning_and_planck
#print axioms original_fixed_tension_carrier_scale
end
end SAQG.Full.Dynamics.MovingShearDetuning

/- Exact hoisted proof source: MovingShearRescale.lean; SHA256 ff9f946713ca9b98df591fe5ddd9152fda779f3272b1c1afcaba30d372bac4ca -/


/-! §30.3 (8204–8208): rescaling the actual first-order body so
every squared mass and held load scale together preserves weights,
and rescales the absolute guide work and inertia. This is a preparation
prescription, not a physical derivation of the aperture. -/
namespace SAQG.Full.Dynamics.MovingShearRescale
open SAQG.Quantum MeasureTheory Set
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 800000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def scaleBody (S : SpectralPort ι) (r : ℝ) (hr : 0<r) : SpectralPort ι :=
  ⟨fun i => r*S.mass i,S.column,fun i => mul_pos hr (S.positive i),S.unit⟩

theorem original_scaled_body_keeps_weight (S : SpectralPort ι) (r : ℝ) (hr : 0<r) (i : ι) :
    (scaleBody S r hr).w i=S.w i := by
  unfold SpectralPort.w
  have h (j : ι) : ((scaleBody S r hr).p j*(scaleBody S r hr).mass i)/
      ((scaleBody S r hr).mass i+(scaleBody S r hr).mass j) =
        S.p j*S.mass i/(S.mass i+S.mass j) := by
    change (S.p j*(r*S.mass i))/(r*S.mass i+r*S.mass j)=_
    rw [← mul_add]
    have hS := (add_pos (S.positive i) (S.positive j)).ne'
    field_simp [hr.ne',hS]
  simp_rw [h]
  rfl

theorem actual_scaled_port_resolvent (S : SpectralPort ι) (r L : ℝ) (hr : 0<r) (hL : 0≤L) :
    (scaleBody S r hr).T (r^2*L)=S.T L/r^2 := by
  rw [(scaleBody S r hr).exact_positive_decomposition _ (by positivity),
    S.exact_positive_decomposition _ hL,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [original_scaled_body_keeps_weight S r hr i]
  change S.w i/(r^2*L+(r*S.mass i)^2)=_
  have hP : 0<L+S.mass i^2 := by have := S.positive i; positivity
  rw [mul_pow,← mul_add]
  field_simp [hr.ne',hP.ne']

theorem actual_scaled_guide_density (S : SpectralPort ι) (r x a b L : ℝ)
    (hr : 0<r) (hL : 0≤L) :
    staticDensity (scaleBody S r hr).dynamics (r^2*x) (r^2*a) (r^2*b) (r^2*L) =
      staticDensity S.dynamics x a b L := by
  unfold staticDensity
  rw [(scaleBody S r hr).dynamics_T,S.dynamics_T,actual_scaled_port_resolvent S r L hr hL]
  have h (y : ℝ) : (r^2*y)*(S.T L/r^2)=y*S.T L := by field_simp [hr.ne']
  simp_rw [← mul_add]
  simp only [h]

theorem original_scaled_guide_charge_linear (S : SpectralPort ι) (r x a b : ℝ) (hr : 0<r) :
    guideWorkJ (scaleBody S r hr).dynamics (r^2*x) (r^2*a) (r^2*b) =
      r^2*guideWorkJ S.dynamics x a b := by
  have hMap : (fun L : ℝ => r^2*L) '' Ioi (0:ℝ)=Ioi 0 := by
    ext L
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact mul_pos (sq_pos_of_pos hr) hy
    · intro hL
      refine ⟨L/r^2,div_pos hL (sq_pos_of_pos hr),?_⟩
      field_simp [hr.ne']
  have hInj : InjOn (fun L : ℝ => r^2*L) (Ioi 0) :=
    fun x _ y _ e => mul_left_cancel₀ (pow_ne_zero _ hr.ne') e
  have hD (L : ℝ) (_ : L∈Ioi (0:ℝ)) :
      HasDerivWithinAt (fun t : ℝ => r^2*t) (r^2) (Ioi 0) L := by
    simpa using ((hasDerivAt_id L).const_mul (r^2)).hasDerivWithinAt
  have HI := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hD hInj
    (staticDensity (scaleBody S r hr).dynamics (r^2*x) (r^2*a) (r^2*b))
  rw [hMap] at HI
  have hInt : (∫ L in Ioi (0:ℝ), staticDensity (scaleBody S r hr).dynamics (r^2*x) (r^2*a) (r^2*b) L) =
      r^2*∫ L in Ioi (0:ℝ), staticDensity S.dynamics x a b L := by
    rw [HI,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro L hL
    change |r^2| • staticDensity (scaleBody S r hr).dynamics (r^2*x) (r^2*a) (r^2*b) (r^2*L) = _
    rw [abs_of_nonneg (sq_nonneg r),smul_eq_mul,actual_scaled_guide_density S r x a b L hr (show 0<L from hL).le]
  unfold guideWorkJ
  rw [hInt]
  ring


/-- The original normalized physical inertia can match a specified
positive aperture algebraically. The body must still admit these
rescaled parameters; no existence of that hardware is inferred. -/
theorem original_aperture_rescaling (S : SpectralPort ι) (M x a b A : ℝ)
    (hA : 0<A) (hF : 0<M*guideWorkJ S.dynamics x a b/(4*Real.pi)) :
    ∃ r : ℝ, ∃ hr : 0<r,
      M*guideWorkJ (scaleBody S r hr).dynamics (r^2*x) (r^2*a) (r^2*b)/(4*Real.pi)=1/(4*A) ∧
      (∀ i j, ((scaleBody S r hr).mass j^2-(scaleBody S r hr).mass i^2)/
        (scaleBody S r hr).mass i^2=(S.mass j^2-S.mass i^2)/S.mass i^2) := by
  let F := M*guideWorkJ S.dynamics x a b/(4*Real.pi)
  let t := 1/(4*A)
  have ht : 0<t := by unfold t; positivity
  have hf : 0<F := hF
  let r := Real.sqrt (t/F)
  have hr : 0<r := Real.sqrt_pos.mpr (div_pos ht hf)
  refine ⟨r,hr,?_,?_⟩
  · rw [original_scaled_guide_charge_linear S r x a b hr]
    calc
      _ = r^2*F := by unfold F; ring
      _ = t := by rw [Real.sq_sqrt (div_pos ht hf).le,div_mul_cancel₀ _ hf.ne']
  · intro i j
    change ((r*S.mass j)^2-(r*S.mass i)^2)/(r*S.mass i)^2=_
    field_simp [hr.ne',(S.positive i).ne'] <;> ring

#print axioms original_scaled_body_keeps_weight
#print axioms actual_scaled_port_resolvent
#print axioms original_scaled_guide_charge_linear
#print axioms original_aperture_rescaling
end
end SAQG.Full.Dynamics.MovingShearRescale

/- Exact hoisted proof source: MovingShearOpticalTomography.lean; SHA256 cbf3dc40d0a16010d573fca67d43b516d600e32419395b245fe685ad46913c11 -/


/-! End-to-end §30.2: actually invert the measured first-band
clamped absorption, integrate the reconstructed contact amplitude,
and recover the higher-return rational function without supplying
unobserved eigenvalue derivatives or load data. -/
namespace SAQG.Full.Dynamics.MovingShearOpticalTomography
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio SAQG.Full.Dynamics.MovingShearFirstOptical
open SAQG.Full.Dynamics.MovingShearOpticalAbel SAQG.Full.Dynamics.MovingShearAbelInverse
open SAQG.Full.Dynamics.MovingShearLoadReconstruction SAQG.Full.Dynamics.MovingShearGapChart
open SAQG.Full.Dynamics.MovingShearCentred
open SAQG.Release.MeasuredFirstBranch SAQG.Release.FirstBandProfile SAQG.Release.FirstBandContactMeasure
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def amplitudeFromOptics (p : ℝ → ℝ) (lo M : ℝ) (h : ℝ) : ℝ :=
  (2/Real.pi)*deriv (abel (sensor p lo M)) h

def loadFromOptics (p : ℝ → ℝ) (lo M q h : ℝ) : ℝ :=
  h/q*Real.exp (∫ t in Ioo (0:ℝ) h,(amplitudeFromOptics p lo M t)⁻¹-t⁻¹)

theorem original_same_optical_record_recovers_return (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b η : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (hη : 0<η) (hg : ∀ i, η≤S.mass i^2) (hw : ∀ i, 0<S.w i)
    (hd : Function.Injective (baseGap S)) :
    let lo := edge S x
    let hi := window S B x a b hx
    let Q := mixedExposureShearMeasure S x a b η hx hη hg
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (density R lo) (spectralDensity Q)
    let q := chartWeight S B x
    p =ᵐ[volume] spectralDensity Q ∧
    ∀ h∈Ioo (0:ℝ) ((hi-lo)/4),
      amplitudeFromOptics p lo M h=amplitude S B x hx h ∧
      loadFromOptics p lo M q h=inverseGap (lowest S) x a b h ∧
      q/h-(loadFromOptics p lo M q h)⁻¹=higherReturn S x hx h := by
  intro lo hi Q R p q
  obtain ⟨hRN,hInv⟩ := original_actual_abel_inversion S B M x a b η hM hx ha hb hη hg hw hd
  refine ⟨hRN,?_⟩
  have hA (h : ℝ) (hh : h∈Ioo (0:ℝ) ((hi-lo)/4)) :
      amplitudeFromOptics p lo M h=amplitude S B x hx h := by
    unfold amplitudeFromOptics
    have H := (hInv h hh).deriv
    change deriv (abel (sensor p lo M)) h=(Real.pi/2)*amplitude S B x hx h at H
    rw [H]
    field_simp [Real.pi_ne_zero]
  intro h hh
  have hCap : h<gapAt S B x hx := by
    have H := original_window_below_other_poles S B x a b hx
    change hi≤_ at H
    unfold lo edge gapAt at *
    linarith [hh.2]
  have hW : h∈Ioo (0:ℝ) (lowest S (x+min a b)-lowest S x) := by
    have H : hi≤edge S (x+min a b) := min_le_left _ _
    unfold lo edge at *
    exact ⟨hh.1,by linarith [hh.2]⟩
  have hEq : (∫ t in Ioo (0:ℝ) h,(amplitudeFromOptics p lo M t)⁻¹-t⁻¹)=
      ∫ t in Ioo (0:ℝ) h,(amplitude S B x hx t)⁻¹-t⁻¹ := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change (amplitudeFromOptics p lo M t)⁻¹-t⁻¹=(amplitude S B x hx t)⁻¹-t⁻¹
    rw [hA t ⟨ht.1,ht.2.trans hh.2⟩]
  have hT : loadFromOptics p lo M q h=inverseGap (lowest S) x a b h := by
    unfold loadFromOptics
    rw [hEq]
    exact (original_load_reconstruction_exponential S B x a b hx ha hb hw hd hW hCap).2.symm
  have hs := (original_window_ratio_centre S B x a b hx ha hb hw hd h hW hCap).2.1
  change inverseGap (lowest S) x a b h=h/(q-h*higherReturn S x hx h) at hs
  refine ⟨hA h hh,hT,?_⟩
  rw [hT,hs,inv_div]
  field_simp [hh.1.ne']
  <;> ring

#print axioms original_same_optical_record_recovers_return
end
end SAQG.Full.Dynamics.MovingShearOpticalTomography

/- Exact hoisted proof source: MovingShearSpecimenScale.lean; SHA256 21aef683a839c3f9042784e8f7b572c00875d064311531da151cf03fbacc373c -/


/-! §30.3 (8184–8189): explicit two-sided absolute signal and
frequency-separation scales for the original closed compliance
operating point. This gives the inverse frequency scale for a
resolution criterion, not a theorem about a particular detector. -/
namespace SAQG.Full.Dynamics.MovingShearSpecimenScale
open SAQG.Quantum SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.MovingShearSpecimen SAQG.Full.Dynamics.MovingShearSpecimenOptical
open SAQG.Full.Dynamics.MovingShearBeta SAQG.Full.Dynamics.MovingShearFirstOptical SAQG.Full.Dynamics.Section16PoleOnset
open SAQG.Release.FirstBandProfile SAQG.Release.MeasuredFirstBranch
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedChart
noncomputable section
set_option maxHeartbeats 850000

theorem original_specimen_frequency_resolution_scale (m Δ : ℝ) (hm : 0<m)
    (hΔ : 0<Δ) (hWidth : Δ<2*m^2) :
    let Ω := Real.sqrt (4*m^2+Δ)-2*m
    Δ/((Real.sqrt 6+2)*m) ≤ Ω ∧ Ω ≤ Δ/(4*m) ∧
      4*m/Δ ≤ Ω⁻¹ ∧ Ω⁻¹≤((Real.sqrt 6+2)*m)/Δ := by
  intro Ω
  let k := Real.sqrt (4*m^2+Δ)
  let A := (Real.sqrt 6+2)*m
  have hq : k^2=4*m^2+Δ := Real.sq_sqrt (by positivity)
  have hk : 2*m≤k := by
    have H := Real.sqrt_le_sqrt (show (2*m)^2≤4*m^2+Δ by nlinarith)
    rw [Real.sqrt_sq_eq_abs,abs_of_pos (by positivity : 0<2*m)] at H
    exact H
  have hK : k≤Real.sqrt 6*m := by
    have H := Real.sqrt_le_sqrt (show 4*m^2+Δ≤6*m^2 by linarith)
    calc
      k ≤ Real.sqrt (6*m^2) := H
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤6),Real.sqrt_sq_eq_abs,abs_of_pos hm]
  have hZ : 0<k+2*m := by linarith
  have hA : 0<A := by unfold A; positivity
  have hR : Ω=Δ/(k+2*m) := by
    apply (eq_div_iff hZ.ne').2
    change (k-2*m)*(k+2*m)=Δ
    linear_combination hq
  have hLow : Δ/A≤Ω := by
    rw [hR]
    exact div_le_div_of_nonneg_left hΔ.le hZ (by unfold A; linarith)
  have hHigh : Ω≤Δ/(4*m) := by
    rw [hR]
    exact div_le_div_of_nonneg_left hΔ.le (by positivity) (by linarith)
  have hΩ : 0<Ω := by rw [hR]; positivity
  refine ⟨hLow,hHigh,?_,?_⟩
  · simpa only [inv_div] using (inv_anti₀ hΩ hHigh)
  · simpa only [inv_div] using (inv_anti₀ (div_pos hΔ hA) hLow)

theorem original_specimen_absolute_transmitted_signal (S : SpectralPort (Fin 2))
    (M m Δ : ℝ) (hM : 0<M) (hm : 0<m) (hΔ : 0<Δ) (hWidth : Δ<2*m^2)
    (hS : ∀ i, S.mass i=specimenMass m Δ i) (hw0 : S.w 0=1/2) (hw1 : S.w 1=1/2)
    (hd : Function.Injective (baseGap S)) :
    let s := 4*m^2+Δ
    let ρp := poleTraceDensity S M 0 Δ Δ le_rfl hΔ.le hΔ.le s
    M*(2*m)/(96*Real.pi)*Δ^((3:ℝ)/2) ≤ ρp ∧
    ρp ≤ M*(Real.sqrt 6*m)/(96*Real.pi)*Δ^((3:ℝ)/2) := by
  intro s ρp
  let B := actualSpecimenFirstTwo S m Δ hΔ hS
  have hO := (original_specimen_operating_thresholds S m Δ hm hΔ hS hw0 hw1 hd).1
  have hP := original_transmitted_pole_formula S B M 0 Δ Δ s le_rfl hΔ hΔ hO
  have hF := zero_load_first S B
  change lowest S 0=baseGap S 0 at hF
  rw [show baseGap S 0=m^2 by unfold baseGap; rw [hS 0]; simp [specimenMass]] at hF
  have hE : edge S 0=4*m^2 := by unfold edge; rw [hF]
  have hD : s-edge S 0=Δ := by unfold s; rw [hE]; ring
  have hMδ : 0≤M*Δ^((3:ℝ)/2)/(96*Real.pi) := by positivity
  have hρ : ρp=(M*Δ^((3:ℝ)/2)/(96*Real.pi))*Real.sqrt s := by
    change ρp=literalPoleOpening (edge S 0) M (s-edge S 0) at hP
    rw [hP,hD,literalPoleOpening]
    rw [hE,show 4*m^2+Δ=s from rfl]
    rw [show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add hΔ,Real.rpow_one,Real.sqrt_eq_rpow Δ]
    ring
  have hSq : 2*m≤Real.sqrt s ∧ Real.sqrt s≤Real.sqrt 6*m := by
    constructor
    · have H := Real.sqrt_le_sqrt (show (2*m)^2≤s by unfold s; nlinarith)
      rwa [Real.sqrt_sq_eq_abs,abs_of_pos (by positivity : 0<2*m)] at H
    · have H := Real.sqrt_le_sqrt (show s≤6*m^2 by unfold s; linarith)
      rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤6),Real.sqrt_sq_eq_abs,abs_of_pos hm] at H
  rw [hρ]
  constructor
  · calc
      _ = (M*Δ^((3:ℝ)/2)/(96*Real.pi))*(2*m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSq.1 hMδ
  · calc
      _ ≤ (M*Δ^((3:ℝ)/2)/(96*Real.pi))*(Real.sqrt 6*m) :=
        mul_le_mul_of_nonneg_left hSq.2 hMδ
      _ = _ := by ring

#print axioms original_specimen_frequency_resolution_scale
#print axioms original_specimen_absolute_transmitted_signal
end
end SAQG.Full.Dynamics.MovingShearSpecimenScale

/- Exact hoisted proof source: MovingShearFarPole.lean; SHA256 428e272bbf45b57e43f570c556942d288d9a3ae7f992fbda280e1d47cd48bfc9 -/


/-! §30.2 (8133–8135): exact quantitative reason why distant
reconstructed visible poles can be difficult to distinguish.
This compares the post-inversion return, not an estimate for a
particular noisy detector or raw-spectrum sampling protocol. -/
namespace SAQG.Full.Dynamics.MovingShearFarPole
noncomputable section

theorem original_far_pole_sensitivity (w d e U L h : ℝ)
    (hw : 0≤w) (hLU : U<L) (hd : L≤d) (he : L≤e) (hh : h≤U) :
    |w/(d-h)-w/(e-h)|≤w*|e-d|/(L-U)^2 := by
  have hA : 0<d-h := by linarith
  have hB : 0<e-h := by linarith
  have hC : 0<L-U := sub_pos.mpr hLU
  have hF : w/(d-h)-w/(e-h)=w*(e-d)/((d-h)*(e-h)) := by
    field_simp [hA.ne',hB.ne']
    <;> ring
  rw [hF,abs_div,abs_mul,abs_of_nonneg hw,abs_of_pos (mul_pos hA hB)]
  apply div_le_div_of_nonneg_left (mul_nonneg hw (abs_nonneg _)) (by positivity)
  rw [pow_two]
  exact mul_le_mul (by linarith) (by linarith) hC.le hA.le

theorem original_distinct_remote_poles_arbitrarily_close (w U ε : ℝ)
    (hw : 0<w) (hε : 0<ε) :
    ∃ d e : ℝ, U<d ∧ e=d+1 ∧
      ∀ h≤U, |w/(d-h)-w/(e-h)|<ε := by
  let K := Real.sqrt (w/ε)+1
  let d := U+K
  let e := d+1
  have hK : 0<K := by dsimp [K]; positivity
  have hK₂ : w/ε<K^2 := by
    have H := Real.sq_sqrt (show 0≤w/ε by positivity)
    dsimp [K]
    nlinarith [Real.sqrt_nonneg (w/ε)]
  refine ⟨d,e,by dsimp [d]; linarith,rfl,?_⟩
  intro h hh
  have H := original_far_pole_sensitivity w d e U d h hw.le (by dsimp [d]; linarith) le_rfl
    (by dsimp [e]; linarith) hh
  have hΔ : e-d=1 := by unfold e; ring
  have hKD : d-U=K := by unfold d; ring
  rw [hΔ,hKD,abs_one,mul_one] at H
  apply H.trans_lt
  apply (div_lt_iff₀ (sq_pos_of_pos hK)).2
  have H := (div_lt_iff₀ hε).1 hK₂
  simpa only [mul_comm] using H

#print axioms original_far_pole_sensitivity
#print axioms original_distinct_remote_poles_arbitrarily_close
end
end SAQG.Full.Dynamics.MovingShearFarPole
