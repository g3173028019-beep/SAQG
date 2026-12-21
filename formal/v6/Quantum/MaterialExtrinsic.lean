import Quantum.MaterialSpatialRank
import Quantum.Triplet

/-! The mixed and yy normal forms of the actual compact field in §9.
The compact perturbation is inserted in the manuscript's middle frame;
the derivative is taken after computing the pullback metric of the family. -/
open Matrix NormedSpace Set
open scoped Matrix Matrix.Norms.Operator ComplexConjugate BigOperators
namespace SAQG.Quantum.MaterialExtrinsic
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietMaterialReference
noncomputable section
set_option maxHeartbeats 500000

def transported (R : M3) (y : ℝ) : M3 := Ad t3 R y

def leftPerturbed (R : M3) (ε y : ℝ) : M3 :=
  E Q y * E R ε * E t3 (-y)

def leftPerturbedInv (R : M3) (ε y : ℝ) : M3 :=
  E t3 y * (E R (-ε) * E Q (-y))

private theorem left_inverse (R : M3) (ε y : ℝ) :
    leftPerturbedInv R ε y * leftPerturbed R ε y = 1 := by
  simp only [leftPerturbedInv,leftPerturbed,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E Q (-y)) (E Q y),E_cancel',Matrix.one_mul,
    ← Matrix.mul_assoc (E R (-ε)) (E R ε),E_cancel',Matrix.one_mul,E_cancel]

private theorem left_right_inverse (R : M3) (ε y : ℝ) :
    leftPerturbed R ε y * leftPerturbedInv R ε y = 1 := by
  simp only [leftPerturbedInv,leftPerturbed,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E t3 (-y)) (E t3 y),E_cancel',Matrix.one_mul,
    ← Matrix.mul_assoc (E R ε) (E R (-ε)),E_cancel,Matrix.one_mul,E_cancel]

private theorem E_unit (R : M3) (t : ℝ) : IsUnit (E R t) :=
  ⟨⟨E R t,E R (-t), E_cancel R t, E_cancel' R t⟩,rfl⟩

theorem actual_middle_insertion (R : M3) (ε y : ℝ) :
    leftPerturbed R ε y = P0 y * E (transported R y) ε := by
  have hi : (E t3 y)⁻¹=E t3 (-y) := Matrix.inv_eq_right_inv (E_cancel t3 y)
  have h := E_similarity (transported R y) (E t3 y) R (E_unit t3 y) (by rw [hi]; rfl) ε
  rw [h,hi,P0]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E t3 (-y)) (E t3 y),E_cancel',Matrix.one_mul]
  simp [leftPerturbed,Matrix.mul_assoc]

theorem actual_middle_at_zero (R : M3) (y : ℝ) :
    leftPerturbed R 0 y=P0 y := by rw [actual_middle_insertion,E_zero,Matrix.mul_one]

private theorem paired_left_current (R : M3) (ε y : ℝ) :
    leftPerturbedInv R ε y * opVelocity (leftPerturbed R ε) y =
      Ad t3 (Ad R Q (-ε)) y-t3 := by
  have he : (fun t => E t3 (-t)) = E (-t3) := by
    funext t
    simp [E,neg_smul,smul_neg]
  have hR : HasDerivAt (fun t => E t3 (-t)) (-(E t3 (-y)*t3)) y := by
    rw [he,congrFun he y,← Matrix.mul_neg]
    exact E_derivative (-t3) y
  have h := (((E_derivative Q y).mul_const (E R ε)).fun_mul hR).deriv
  change opVelocity (leftPerturbed R ε) y = _ at h
  rw [h]
  simp only [leftPerturbedInv,Matrix.mul_add,Matrix.mul_neg,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E Q (-y)) (E Q y),E_cancel',Matrix.one_mul,
    ← Matrix.mul_assoc (E Q (-y)) (E Q y),E_cancel',Matrix.one_mul,
    ← Matrix.mul_assoc (E R (-ε)) (E R ε),E_cancel',Matrix.one_mul,
    ← Matrix.mul_assoc (E t3 y) (E t3 (-y)),E_cancel,Matrix.one_mul,sub_eq_add_neg,Ad,Ad]
  simp only [Matrix.mul_assoc,neg_neg]

def angular (R : M3) (ε y : ℝ) : M3 :=
  Ad t3 (Ad R Q (-ε)) y-t3

private theorem bracket_add_right (A B C : M3) :
    bracket A (B+C) = bracket A B + bracket A C := by
  unfold bracket
  noncomm_ring

private theorem bracket_Ad (H X Y : M3) (s : ℝ) :
    bracket (Ad H X s) (Ad H Y s) = Ad H (bracket X Y) s := by
  simp only [bracket,Ad,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E H (-s)) (E H s),E_cancel',Matrix.one_mul,
    ← Matrix.mul_assoc (E H (-s)) (E H s),E_cancel',Matrix.one_mul]

private theorem ad_deriv_zero (R X : M3) :
    HasDerivAt (fun ε : ℝ => Ad R X (-ε)) (bracket X R) 0 := by
  have he : (fun ε : ℝ => E R (-ε))=E (-R) := by
    funext ε
    simp [E,neg_smul,smul_neg]
  change HasDerivAt (fun ε : ℝ => E R (-ε)*X*E R (-(-ε))) _ 0
  simp only [neg_neg]
  simp_rw [show ∀ ε : ℝ, E R (-ε)=E (-R) ε from fun ε => congrFun he ε]
  have h := (((E_derivative (-R) 0).mul_const X).fun_mul (E_derivative R 0))
  simp only [E_zero,Matrix.one_mul,Matrix.mul_one,Matrix.neg_mul] at h
  unfold bracket
  rw [sub_eq_add_neg,add_comm]
  exact h

theorem angular_at_zero (R : M3) (y : ℝ) : angular R 0 y=J y := by
  simp [angular,Ad, E_zero, Q,J,Matrix.mul_add,Matrix.add_mul,
    show E t3 y*t3*E t3 (-y)=t3 from Ad_self t3 y]

theorem actual_angular_perturbation (R : M3) (y : ℝ) :
    HasDerivAt (fun ε : ℝ => angular R ε y)
      (bracket (J y) (transported R y)+bracket t3 (transported R y)) 0 := by
  have h := ((((ad_deriv_zero R Q).const_mul (E t3 y)).mul_const (E t3 (-y))).sub_const t3)
  change HasDerivAt (fun ε : ℝ => angular R ε y) (Ad t3 (bracket Q R) y) 0 at h
  rw [← bracket_Ad,Q,Ad_add,Ad_self,bracket_add] at h
  exact h

theorem actual_J_angular_derivative (y : ℝ) :
    HasDerivAt J (bracket t3 (J y)) y := by
  have he : (fun t => E t3 (-t)) = E (-t3) := by
    funext t
    simp [E,neg_smul,smul_neg]
  have hR : HasDerivAt (fun t => E t3 (-t)) (-(E t3 (-y)*t3)) y := by
    rw [he,congrFun he y,← Matrix.mul_neg]
    exact E_derivative (-t3) y
  have h := (((E_derivative t3 y).mul_const A).fun_mul hR)
  change HasDerivAt J _ y at h
  convert h using 1
  unfold bracket J Ad
  rw [← Matrix.mul_assoc t3,← Matrix.mul_assoc t3,(E_commutes_generator t3 y).eq]
  noncomm_ring

private theorem transported_off (R : M3) (hR : Off R) (y : ℝ) :
    Off (transported R y) := by
  unfold transported Ad
  rw [t3,E_diagonal,E_diagonal]
  intro i j h
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal,hR i j h]

private theorem bracket_t3_off (R : M3) (hR : Off R) :
    Off (bracket t3 R) := by
  intro i j h
  unfold bracket
  rw [t3]
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal,hR i j h]

private theorem pair_cyclic_bracket (κ : ℝ) (K X R : M3) :
    pair κ K (bracket X R) = pair κ (bracket K X) R := by
  simp only [pair,bracket,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub]
  rw [← Matrix.mul_assoc K,← Matrix.mul_assoc K,Matrix.trace_mul_cycle K R X]

private theorem pair_off_block (κ : ℝ) (X K : M3) (hx : Off X) (hk : Block K) :
    pair κ X K = 0 := by
  unfold pair
  rw [trace_block_off X K hx hk]
  simp

private def traceReal (κ : ℝ) : M3 →L[ℝ] ℝ :=
  (-κ) • (Complex.reCLM.comp (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap)

private theorem traceReal_apply (κ : ℝ) (X : M3) :
    traceReal κ X = -κ * X.trace.re := rfl

private theorem pair_derivative {x : ℝ} {F G : ℝ → M3} {dF dG : M3}
    (κ : ℝ) (hf : HasDerivAt F dF x) (hg : HasDerivAt G dG x) :
    HasDerivAt (fun s => pair κ (F s) (G s))
      (pair κ dF (G x)+pair κ (F x) dG) x := by
  have h := (traceReal κ).hasFDerivAt.comp_hasDerivAt x (hf.fun_mul hg)
  change HasDerivAt (fun s => traceReal κ (F s * G s))
    (traceReal κ (dF * G x + F x * dG)) x at h
  rw [map_add,traceReal_apply,traceReal_apply] at h
  simpa only [traceReal_apply,pair] using h

theorem actual_angular_cross_variation (κ : ℝ) (K R : M3) (y : ℝ)
    (hK : Block K) (hR : Off R) :
    HasDerivAt (fun ε : ℝ => pair κ K (angular R ε y))
      (pair κ (bracket K (J y)) (transported R y)) 0 := by
  have h := pair_derivative κ (hasDerivAt_const (0:ℝ) K) (actual_angular_perturbation R y)
  rw [show pair κ (0:M3) (angular R 0 y)=0 by simp [pair], zero_add,
    pair_add_right,pair_cyclic_bracket κ K (J y),pair_symm κ K (bracket t3 _),
    pair_off_block κ _ K (bracket_t3_off _ (transported_off R hR y)) hK,add_zero] at h
  exact h

theorem actual_angular_square_variation (κ : ℝ) (R : M3) (y : ℝ) :
    HasDerivAt (fun ε : ℝ => pair κ (angular R ε y) (angular R ε y))
      (-2*pair κ (opVelocity J y) (transported R y)) 0 := by
  have h := pair_derivative κ (actual_angular_perturbation R y) (actual_angular_perturbation R y)
  rw [angular_at_zero,pair_symm κ (_+_) (J y),pair_add_right,
    pair_cyclic_bracket κ (J y) (J y),show bracket (J y) (J y)=0 by simp [bracket],
    show pair κ (0:M3) (transported R y)=0 by simp [pair],zero_add,pair_cyclic_bracket κ (J y) t3] at h
  have he : bracket (J y) t3 = - opVelocity J y := by
    have hJ := (actual_J_angular_derivative y).deriv
    change opVelocity J y = _ at hJ
    rw [hJ]
    unfold bracket
    abel
  rw [he,show pair κ (-opVelocity J y) (transported R y) =
    -pair κ (opVelocity J y) (transported R y) by simp [pair]] at h
  convert h using 1
  ring


section Native

def sourceFs (S0 d x : ℝ) : ℝ := (f S0 d x+Z S0 d x)/Real.sqrt 2
def sourceZc (S0 d x : ℝ) : ℝ := (Z S0 d x-f S0 d x)/Real.sqrt 2
def sourceBar (S0 d a b x z : ℝ) : ℝ := z+b*sourceFs S0 d x/a

def blockPart (κ k θ Zc bar : ℝ) : M3 :=
  E (T0 κ) Zc * G (k*bar) θ (k*bar)

def material (κ k θ S0 d a b : ℝ) (R : M3) (ε x y z : ℝ) : M3 :=
  leftPerturbed R ε y * blockPart κ k θ (sourceZc S0 d x) (sourceBar S0 d a b x z)

theorem actual_reference_and_middle_frame (κ k θ S0 d a b : ℝ) (R : M3) (ε x y z : ℝ) :
    material κ k θ S0 d a b R ε x y z =
    P0 y*E (transported R y) ε*
      (E (T0 κ) (sourceZc S0 d x)*
        G (k*sourceBar S0 d a b x z) θ (k*sourceBar S0 d a b x z)) := by
  rw [material,actual_middle_insertion,blockPart]

private theorem source_zero (S0 d a b : ℝ) :
    sourceZc S0 d 0=0 ∧ sourceBar S0 d a b 0 0=0 := by
  simp [sourceZc,sourceBar,sourceFs,Z,f]

private theorem source_equator_rates (S0 d a b : ℝ) (hd : d≠0) (h : 0<S0^2-d^2) :
    HasDerivAt (sourceZc S0 d) (1/Real.sqrt 2) 0 ∧
    HasDerivAt (fun x : ℝ => sourceBar S0 d a b x 0) (shearRate a b) 0 := by
  obtain ⟨r,hr,hn⟩ := meridian_tube_exists S0 d h
  have hZ := Z_hasDeriv S0 d r 0 ⟨by linarith,hr⟩ hr (fun u hu => (hn u hu).1)
  have hf := f_hasDeriv S0 d 0 (by simpa [S] using h) hd
  rw [(equator_values S0 d).2.2.1] at hf
  rw [(equator_values S0 d).2.2.2] at hZ
  constructor
  · unfold sourceZc
    simpa only [sub_zero] using (hZ.fun_sub hf).div_const (Real.sqrt 2)
  · have hD := ((((hf.fun_add hZ).div_const (Real.sqrt 2)).const_mul b).div_const a).const_add 0
    simpa only [sourceBar,sourceFs,shearRate,meridianFsRate,zero_add] using hD

private theorem block_part_right_current (κ k θ dZc dbar : ℝ) {Zc bar : ℝ → ℝ}
    (hZ0 : Zc 0=0) (hz0 : bar 0=0) (hZ : HasDerivAt Zc dZc 0) (hz : HasDerivAt bar dbar 0) :
    opVelocity (fun s => blockPart κ k θ (Zc s) (bar s)) 0 * GInv 0 θ 0 =
      dZc • T0 κ + dbar • Kz k θ := by
  have hk := (hasDerivAt_id (0:ℝ)).const_mul k
  have hk0 : 0 = k*(id (0:ℝ)) := by simp
  have hE := (E_derivative t3 0).scomp_of_eq 0 hk hk0
  simp only [E_zero,Matrix.one_mul, mul_one,Function.comp_def,id_eq] at hE
  have hGc := (hE.mul_const (E t2 θ)).fun_mul hE
  change HasDerivAt (fun s : ℝ => G (k*s) θ (k*s)) _ 0 at hGc
  have hGa := hGc.differentiableAt.hasDerivAt.scomp_of_eq 0 hz hz0.symm
  change HasDerivAt (fun s : ℝ => G (k*bar s) θ (k*bar s))
    (dbar • opVelocity (fun s => G (k*s) θ (k*s)) 0) 0 at hGa
  have hEa := (E_derivative (T0 κ) 0).scomp_of_eq 0 hZ hZ0.symm
  simp only [E_zero,Matrix.one_mul,Function.comp_def] at hEa
  have hv := (hEa.fun_mul hGa).deriv
  change opVelocity (fun s => blockPart κ k θ (Zc s) (bar s)) 0 = _ at hv
  rw [hv,hZ0,hz0,mul_zero,E_zero,Matrix.one_mul,Matrix.add_mul,
    Matrix.mul_assoc _ (G 0 θ 0),G_inverse,Matrix.mul_one,Matrix.smul_mul]
  have hK := actual_Euler_current 0 θ 0 k 0 k
  simpa only [zero_add,zero_mul,add_zero,Kz] using
    congrArg (fun Y : M3 => dZc • T0 κ+dbar • Y)
      (by simpa only [zero_add,zero_mul,add_zero,Kz] using hK :
        opVelocity (fun s => G (k*s) θ (k*s)) 0*GInv 0 θ 0=Kz k θ)

def baseInverse (θ : ℝ) (R : M3) (ε y : ℝ) : M3 :=
  GInv 0 θ 0 * leftPerturbedInv R ε y

theorem actual_equator_inverse (κ k θ S0 d a b : ℝ) (R : M3) (ε y : ℝ) :
    baseInverse θ R ε y * material κ k θ S0 d a b R ε 0 y 0=1 ∧
    material κ k θ S0 d a b R ε 0 y 0 * baseInverse θ R ε y=1 := by
  obtain ⟨hZ,hz⟩ := source_zero S0 d a b
  simp only [baseInverse,material,hZ,hz,blockPart,E_zero,mul_zero,Matrix.one_mul,Matrix.mul_assoc]
  constructor
  · rw [← Matrix.mul_assoc (leftPerturbedInv R ε y),left_inverse,Matrix.one_mul,
      mul_eq_one_comm.mp (G_inverse 0 θ 0)]
  · rw [← Matrix.mul_assoc (G 0 θ 0) (GInv 0 θ 0),G_inverse,Matrix.one_mul,left_right_inverse]

def tangentX (κ k θ S0 d a b : ℝ) (R : M3) (ε y : ℝ) : M3 :=
  baseInverse θ R ε y * opVelocity (fun x => material κ k θ S0 d a b R ε x y 0) 0

def tangentZ (κ k θ S0 d a b : ℝ) (R : M3) (ε y : ℝ) : M3 :=
  baseInverse θ R ε y * opVelocity (fun z => material κ k θ S0 d a b R ε 0 y z) 0

def tangentY (κ k θ S0 d a b : ℝ) (R : M3) (ε y : ℝ) : M3 :=
  baseInverse θ R ε y * opVelocity (fun v => material κ k θ S0 d a b R ε 0 v 0) y

private theorem trans_tangent (κ k θ dZc dbar : ℝ) {Zc bar : ℝ → ℝ}
    (R : M3) (ε y : ℝ) (hZ0 : Zc 0=0) (hz0 : bar 0=0)
    (hZ : HasDerivAt Zc dZc 0) (hz : HasDerivAt bar dbar 0) :
    baseInverse θ R ε y * opVelocity (fun s => leftPerturbed R ε y *
      blockPart κ k θ (Zc s) (bar s)) 0 =
      GInv 0 θ 0*(dZc • T0 κ+dbar • Kz k θ)*G 0 θ 0 := by
  have hEZ : DifferentiableAt ℝ (fun s => E (T0 κ) (Zc s)) (0:ℝ) :=
    ((E_derivative (T0 κ) 0).scomp_of_eq 0 hZ hZ0.symm).differentiableAt
  have hz' := hz.const_mul k
  have hEb : DifferentiableAt ℝ (fun s => E t3 (k*bar s)) (0:ℝ) := by
    have hD := (E_derivative t3 (k*bar 0)).scomp 0 hz'
    exact hD.differentiableAt
  have hb : DifferentiableAt ℝ (fun s => blockPart κ k θ (Zc s) (bar s)) (0:ℝ) :=
    hEZ.mul ((hEb.mul_const _).mul hEb)
  have hh := (hb.hasDerivAt.const_mul (leftPerturbed R ε y)).deriv
  change opVelocity _ 0 = leftPerturbed R ε y *
    opVelocity (fun s => blockPart κ k θ (Zc s) (bar s)) 0 at hh
  rw [hh,baseInverse,Matrix.mul_assoc,← Matrix.mul_assoc (leftPerturbedInv R ε y),
    left_inverse,Matrix.one_mul,Matrix.mul_assoc]
  have hv := block_part_right_current κ k θ dZc dbar hZ0 hz0 hZ hz
  rw [← hv,Matrix.mul_assoc,mul_eq_one_comm.mp (G_inverse 0 θ 0),
    Matrix.mul_one]

theorem actual_transverse_currents (κ k θ S0 d a b : ℝ) (R : M3) (ε y : ℝ)
    (hd : d≠0) (h : 0<S0^2-d^2) :
    tangentX κ k θ S0 d a b R ε y=GInv 0 θ 0*Kx κ k θ (shearRate a b)*G 0 θ 0 ∧
    tangentZ κ k θ S0 d a b R ε y=GInv 0 θ 0*Kz k θ*G 0 θ 0 := by
  obtain ⟨hZ0,hz0⟩ := source_zero S0 d a b
  obtain ⟨hZ,hz⟩ := source_equator_rates S0 d a b hd h
  refine ⟨trans_tangent κ k θ _ _ R ε y hZ0 hz0 hZ hz,?_⟩
  have hzb : sourceBar S0 d a b 0=id := by
    funext z
    simp [sourceBar,sourceFs,Z,f]
  have hh := trans_tangent κ k θ 0 1 (Zc := fun _ => sourceZc S0 d 0)
    (bar := sourceBar S0 d a b 0) R ε y hZ0 hz0 (hasDerivAt_const (0:ℝ) (sourceZc S0 d 0))
    (by rw [hzb]; exact hasDerivAt_id (0:ℝ))
  simpa [tangentZ,material] using hh

theorem actual_y_current (κ k θ S0 d a b : ℝ) (R : M3) (ε y : ℝ) :
    tangentY κ k θ S0 d a b R ε y=GInv 0 θ 0*angular R ε y*G 0 θ 0 := by
  obtain ⟨hZ0,hz0⟩ := source_zero S0 d a b
  have hleft : DifferentiableAt ℝ (leftPerturbed R ε) y := by
    have he : (fun t => E t3 (-t)) = E (-t3) := by
      funext t
      simp [E,neg_smul,smul_neg]
    have hh : leftPerturbed R ε = fun s => E Q s * E R ε * E (-t3) s := by
      funext s
      rw [leftPerturbed,congrFun he s]
    rw [hh]
    exact (((E_derivative Q y).differentiableAt.mul_const _).mul
      (E_derivative (-t3) y).differentiableAt)
  have h := (hleft.hasDerivAt.mul_const (G 0 θ 0)).deriv
  change opVelocity _ y = opVelocity (leftPerturbed R ε) y * G 0 θ 0 at h
  simp only [tangentY,material,hZ0,hz0,blockPart,mul_zero,E_zero,Matrix.one_mul]
  rw [h,baseInverse,Matrix.mul_assoc,← Matrix.mul_assoc (leftPerturbedInv R ε y),
    paired_left_current, Matrix.mul_assoc]
  rfl

private theorem Kx_block (κ k θ l : ℝ) : Block (Kx κ k θ l) := by
  intro i j h
  simp [Kx,Kz,T0_block κ i j h,EulerRight_block 0 θ k 0 k i j h]

/-- First variations of the actual logarithmic pullback, in source coordinates.
All other target factors are unchanged along this particular perturbation. -/
theorem off_normal_native_metric (κ k θ S0 d a b : ℝ) (R : M3) (y : ℝ)
    (hd : d≠0) (h : 0<S0^2-d^2) (hR : Off R) :
    HasDerivAt
      (fun ε : ℝ => pair κ (tangentX κ k θ S0 d a b R ε y) (tangentY κ k θ S0 d a b R ε y))
      (pair κ (bracket (Kx κ k θ (shearRate a b)) (J y)) (transported R y)) 0 ∧
    HasDerivAt
      (fun ε : ℝ => pair κ (tangentZ κ k θ S0 d a b R ε y) (tangentY κ k θ S0 d a b R ε y))
      (pair κ (bracket (Kz k θ) (J y)) (transported R y)) 0 ∧
    HasDerivAt
      (fun ε : ℝ => pair κ (tangentY κ k θ S0 d a b R ε y) (tangentY κ k θ S0 d a b R ε y))
      (-2*pair κ (opVelocity J y) (transported R y)) 0 := by
  have hc (U V : M3) :
      pair κ (GInv 0 θ 0*U*G 0 θ 0) (GInv 0 θ 0*V*G 0 θ 0)=pair κ U V :=
    pair_conjugation κ _ _ U V (G_inverse 0 θ 0)
  simp_rw [(actual_transverse_currents κ k θ S0 d a b R _ y hd h).1,
    (actual_transverse_currents κ k θ S0 d a b R _ y hd h).2,actual_y_current,hc]
  exact ⟨actual_angular_cross_variation κ _ R y (Kx_block _ _ _ _) hR,
    actual_angular_cross_variation κ _ R y (EulerRight_block 0 θ k 0 k) hR,
    actual_angular_square_variation κ R y⟩

end Native

#print axioms actual_middle_insertion
#print axioms actual_angular_perturbation
#print axioms actual_J_angular_derivative
#print axioms actual_reference_and_middle_frame
#print axioms actual_equator_inverse
#print axioms actual_transverse_currents
#print axioms actual_y_current
#print axioms off_normal_native_metric

section RankWitnesses

def testC : M3 := Rc (ju 0) (jv 0)
def testZ : M3 := Rz (ju 0) (jv 0)

private theorem phase_conjugate (y : ℝ) : conj (phase y)=phase (-y) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp [neg_div,map_ofNat]

private theorem t3_diagonal_phase (y : ℝ) : E t3 y=diagonal ![phase y,phase (-y),1] := by
  rw [t3,E_diagonal]
  congr 1
  funext i
  fin_cases i
  · change Complex.exp ((y:ℂ)*(Complex.I/2))=phase y
    unfold phase
    push_cast
    ring
  · change Complex.exp ((y:ℂ)*(-Complex.I/2))=phase (-y)
    unfold phase
    push_cast
    ring
  · simp

private theorem transport_spinor (y : ℝ) (u v : ℂ) :
    transported (off u v) y=off (phase y*u) (phase (-y)*v) := by
  unfold transported Ad
  rw [t3_diagonal_phase,t3_diagonal_phase]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,off,phase_conjugate] <;> ring

theorem transported_testC (y : ℝ) : transported testC y=Rc (ju y) (jv y) := by
  rw [testC,Rc,transport_spinor]
  have h : phase 0=1 := by simp [phase]
  simp only [Rc,ju,jv,neg_zero,h,mul_one]
  congr 1 <;> ring

theorem transported_testZ (y : ℝ) : transported testZ y=Rz (ju y) (jv y) := by
  rw [testZ,Rz,transport_spinor]
  have h : phase 0=1 := by simp [phase]
  simp only [Rz,ju,jv,neg_zero,h,mul_one]
  congr 1 <;> ring

theorem actual_test_tangent_normal (κ k θ a b : ℝ) (y : ℝ) :
    ∀ R ∈ ({testC,testZ} : Set M3), Off R ∧
      pair κ (J y) (transported R y)=0 ∧
      pair κ (Kx κ k θ (shearRate a b)) (transported R y)=0 ∧
      pair κ (Kz k θ) (transported R y)=0 := by
  have hC : Off testC := test_Rc_off _ _
  have hZ : Off testZ := test_Rz_off _ _
  intro R hR
  have hRc : R=testC ∨ R=testZ := by simpa using hR
  have ho : Off R := by rcases hRc with rfl|rfl <;> assumption
  refine ⟨ho,?_,?_,?_⟩
  · rcases hRc with rfl|rfl
    · rw [transported_testC,actual_J_spinor]
      exact test_Rc_normal κ _ _
    · rw [transported_testZ,actual_J_spinor]
      exact test_Rz_normal κ _ _
  · rw [pair_symm]
    exact pair_off_block κ _ _ (transported_off R ho y) (Kx_block _ _ _ _)
  · rw [pair_symm]
    exact pair_off_block κ _ _ (transported_off R ho y) (EulerRight_block 0 θ k 0 k)

/-- The actual spatial mixed 2×2 derivative minor, not a candidate matrix. -/
theorem actual_compact_mixed_minor (κ k θ S0 d a b : ℝ) (y : ℝ)
    (hκ : 0<κ) (hk : k≠0) (hθ : 0<θ) (hθp : θ<Real.pi)
    (hd : d≠0) (h : 0<S0^2-d^2) :
    let xy (R : M3) := deriv (fun ε : ℝ =>
      pair κ (tangentX κ k θ S0 d a b R ε y) (tangentY κ k θ S0 d a b R ε y)) 0
    let zy (R : M3) := deriv (fun ε : ℝ =>
      pair κ (tangentZ κ k θ S0 d a b R ε y) (tangentY κ k θ S0 d a b R ε y)) 0
    let det := xy testC*zy testZ-xy testZ*zy testC
    det=(1/Real.sqrt 2)*((3*κ/2)*centralRate κ)*(3*κ*k*(1+Real.cos θ)/4) ∧ det≠0 := by
  dsimp only
  obtain ⟨hc1,hc2,_⟩ :=
    off_normal_native_metric κ k θ S0 d a b testC y hd h (test_Rc_off _ _)
  obtain ⟨hz1,hz2,_⟩ :=
    off_normal_native_metric κ k θ S0 d a b testZ y hd h (test_Rz_off _ _)
  rw [hc1.deriv,hc2.deriv,hz1.deriv,hz2.deriv,transported_testC,transported_testZ]
  simpa only [Matrix.det_fin_two_of,xyc,xyz,zyc,zyz] using
    actual_off_block_minor κ k θ (shearRate a b) y hκ hk hθ hθp

end RankWitnesses

#print axioms transported_testC
#print axioms transported_testZ
#print axioms actual_test_tangent_normal
#print axioms actual_compact_mixed_minor


section ExactDiagonal

theorem actual_perturbation_vector (κ k θ S0 d a b : ℝ) (R : M3) (x y z : ℝ) :
    HasDerivAt (fun ε : ℝ => material κ k θ S0 d a b R ε x y z)
      (P0 y*transported R y * blockPart κ k θ (sourceZc S0 d x) (sourceBar S0 d a b x z)) 0 := by
  have hg := (((E_derivative (transported R y) 0).const_mul (P0 y)).mul_const
    (blockPart κ k θ (sourceZc S0 d x) (sourceBar S0 d a b x z)))
  have he : (fun ε : ℝ => material κ k θ S0 d a b R ε x y z) =
      (fun ε : ℝ => P0 y*E (transported R y) ε*
        blockPart κ k θ (sourceZc S0 d x) (sourceBar S0 d a b x z)) := by
    funext ε
    rw [material,actual_middle_insertion]
  rw [he]
  simp only [E_zero,Matrix.one_mul] at hg
  exact hg

private theorem yy_test_pair (κ y : ℝ) :
    pair κ (opVelocity J y) (transported testC y)=0 ∧
    pair κ (opVelocity J y) (transported testZ y)=3*κ/4 := by
  have hD := (actual_J_angular_derivative y).deriv
  change opVelocity J y = _ at hD
  have hD' : opVelocity J y = (1/2:ℝ) • Rz (ju y) (jv y) := by
    rw [hD,actual_J_spinor,comm_t3_off]
  obtain ⟨hu,hv⟩ := spinor_equal_norms y
  have hcalc : pair κ (Rz (ju y) (jv y)) (Rc (ju y) (jv y)) =
      2*κ*(Complex.normSq (ju y)-Complex.normSq (jv y)) := by
    rw [Rz,Rc,off_pair]
    simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    left
    ring
  have h1 : pair κ (Rz (ju y) (jv y)) (Rc (ju y) (jv y))=0 := by
    rw [hcalc,hu,hv,sub_self,mul_zero]
  have h2 : pair κ (Rz (ju y) (jv y)) (Rz (ju y) (jv y))=3*κ/2 := by
    rw [Rz,off_pair]
    simp [Complex.mul_re,Complex.mul_im]
    rw [Complex.normSq_apply] at hu hv
    linear_combination κ*2*hu+κ*2*hv
  rw [hD',transported_testC,transported_testZ,pair_smul_left,pair_smul_left,h1,h2]
  constructor <;> ring

theorem actual_compact_yy_test_rows (κ k θ S0 d a b : ℝ) (y : ℝ) (hd : d≠0) (h : 0<S0^2-d^2) :
    let yy (R : M3) := fun ε : ℝ =>
       pair κ (tangentY κ k θ S0 d a b R ε y) (tangentY κ k θ S0 d a b R ε y)
    HasDerivAt (yy testC) 0 0 ∧ HasDerivAt (yy testZ) (-3*κ/2) 0 := by
  dsimp only
  have hC := (off_normal_native_metric κ k θ S0 d a b testC y hd h (test_Rc_off _ _)).2.2
  have hZ := (off_normal_native_metric κ k θ S0 d a b testZ y hd h (test_Rz_off _ _)).2.2
  obtain ⟨hc,hz⟩ := yy_test_pair κ y
  rw [hc,mul_zero] at hC
  rw [hz,show -2*(3*κ/4) = -3*κ/2 by ring] at hZ
  exact ⟨hC,hZ⟩

end ExactDiagonal

#print axioms actual_perturbation_vector
#print axioms actual_compact_yy_test_rows

section GenuineCompact

def skewTraceless (X : M3) : Prop := Xᴴ = -X ∧ X.trace=0

private theorem skewTraceless_add (X Y : M3) (hX : skewTraceless X)
    (hY : skewTraceless Y) : skewTraceless (X+Y) := by
  exact ⟨by rw [Matrix.conjTranspose_add,hX.1,hY.1,neg_add],
    by rw [Matrix.trace_add,hX.2,hY.2,add_zero]⟩

theorem exp_skewTraceless_special (X : M3) (t : ℝ) (hX : skewTraceless X) :
    E X t ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    have hs : (t • X)ᴴ = (-t) • X := by
      rw [real_smul_matrix, Matrix.conjTranspose_smul, hX.1]
      simp only [Complex.star_def,Complex.conj_ofReal,smul_neg,neg_smul,real_smul_matrix]
    have hstar : (E X t)ᴴ=E X (-t) := by
      unfold E
      rw [← Matrix.exp_conjTranspose,hs]
    change E X t * (E X t)ᴴ=1
    rw [hstar,E_cancel]
  · let H : M3 := (-Complex.I) • X
    have hH : H.IsHermitian := by
      change Hᴴ=H
      unfold H
      rw [Matrix.conjTranspose_smul,hX.1]
      simp [Complex.conj_I,smul_neg]
    have htr : H.trace=0 := by
      dsimp only [H]
      rw [Matrix.trace_smul,hX.2,smul_zero]
    have harg : t • X = (Complex.I*(t:ℂ)) • H := by
      change t • X=(Complex.I*(t:ℂ)) • ((-Complex.I) • X)
      rw [real_smul_matrix,smul_smul]
      congr 1
      calc
        (t:ℂ) = (t:ℂ)*1 := by rw [mul_one]
        _ = Complex.I*(t:ℂ)*(-Complex.I) := by
          rw [mul_comm Complex.I (t:ℂ),mul_assoc,mul_neg,Complex.I_mul_I,neg_neg]
    change (exp (t • X)).det=1
    rw [harg]
    exact SAQG.Quantum.exp_I_hermitian_det H hH t htr

theorem actual_off_skew_traceless (u v : ℂ) : skewTraceless (off u v) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [off,Matrix.conjTranspose_apply]
  · simp [Matrix.trace,Matrix.diag,off,Fin.sum_univ_succ]

private theorem reference_A_algebra : skewTraceless A := by
  have he : A=off (Complex.I*c) (Complex.I*c) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,off,c,map_mul,Complex.conj_I,neg_mul]
  rw [he]
  exact actual_off_skew_traceless _ _

private theorem reference_t3_algebra : skewTraceless t3 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [t3,Matrix.conjTranspose_apply,neg_div]
  · simp [t3,Matrix.trace_diagonal,Fin.sum_univ_succ,neg_div]

private theorem reference_t2_algebra : skewTraceless t2 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [t2,Matrix.conjTranspose_apply,Complex.star_def]
  · norm_num [Matrix.trace,Matrix.diag,t2,Fin.sum_univ_succ]

private theorem reference_T0_algebra (κ : ℝ) : skewTraceless (T0 κ) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T0,Matrix.conjTranspose_apply,neg_div,neg_mul]
  · simp [T0,Matrix.trace_diagonal,Fin.sum_univ_succ,div_eq_mul_inv]
    ring

theorem genuine_su3_material (κ k θ S0 d a b : ℝ) (R : M3) (ε x y z : ℝ)
    (hR : skewTraceless R) :
    material κ k θ S0 d a b R ε x y z ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  unfold material leftPerturbed blockPart G
  refine mul_mem ?_ (mul_mem ?_ (mul_mem (mul_mem ?_ ?_) ?_))
  · exact mul_mem (mul_mem (exp_skewTraceless_special Q y
      (skewTraceless_add _ _ reference_A_algebra reference_t3_algebra))
        (exp_skewTraceless_special R ε hR)) (exp_skewTraceless_special t3 (-y) reference_t3_algebra)
  · exact exp_skewTraceless_special _ _ (reference_T0_algebra κ)
  · exact exp_skewTraceless_special _ _ reference_t3_algebra
  · exact exp_skewTraceless_special _ _ reference_t2_algebra
  · exact exp_skewTraceless_special _ _ reference_t3_algebra

theorem actual_perturbed_right_return (R : M3) (ε y : ℝ) :
    leftPerturbed R ε (y+2*Real.pi)=leftPerturbed R ε y*Ws := by
  have ht : E t3 (-(y+2*Real.pi))=E t3 (-y)*Ws := by
    rw [neg_add,E_add,return_block]
  rw [leftPerturbed,leftPerturbed,E_add Q,spectral_period,Matrix.mul_one,ht]
  simp only [Matrix.mul_assoc]

theorem genuine_su3_rank_tests (κ k θ S0 d a b : ℝ) (ε x y z : ℝ) :
    material κ k θ S0 d a b testC ε x y z ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧
    material κ k θ S0 d a b testZ ε x y z ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  ⟨genuine_su3_material _ _ _ _ _ _ _ _ _ _ _ _ (actual_off_skew_traceless _ _),
    genuine_su3_material _ _ _ _ _ _ _ _ _ _ _ _ (actual_off_skew_traceless _ _)⟩

end GenuineCompact

#print axioms exp_skewTraceless_special
#print axioms genuine_su3_material
#print axioms actual_perturbed_right_return
#print axioms genuine_su3_rank_tests


end
end SAQG.Quantum.MaterialExtrinsic

