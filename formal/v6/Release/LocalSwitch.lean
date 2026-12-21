import Release.Detector
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Algebra.Exponential

set_option synthInstance.maxSize 2048
set_option maxRecDepth 1024

namespace SAQG.Release.LocalSwitch
open Set Filter TensorProduct UniformSpace ContinuousLinearMap
open scoped TensorProduct InnerProductSpace Topology
noncomputable section

variable {F R : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]

/-- Actual completed Hilbert tensor product, not the direct-sum state space. -/
abbrev Joint (F R : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] :=
  Completion (F ⊗[ℂ] R)

abbrev Op (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] := F →L[ℂ] F

def pure (x : F) (a : R) : Joint F R := ((x ⊗ₜ[ℂ] a : F ⊗[ℂ] R) : Joint F R)

@[simp] theorem inner_pure (x y : F) (a b : R) :
    ⟪pure x a, pure y b⟫_ℂ = ⟪x,y⟫_ℂ * ⟪a,b⟫_ℂ := by
  simp [pure, Completion.inner_coe, TensorProduct.inner_tmul]

def tensorOp (A : Op F) (B : Op R) : Op (Joint F R) :=
  (TensorProduct.mapL A B).completion

@[simp] theorem tensorOp_pure (A : Op F) (B : Op R) (x : F) (a : R) :
    tensorOp A B (pure x a) = pure (A x) (B a) := by
  rw [pure, tensorOp, ContinuousLinearMap.completion_apply_coe]
  rfl

private theorem joint_ext {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {A B : Joint F R →L[ℂ] W} (h : ∀ x a, A (pure x a) = B (pure x a)) : A = B := by
  ext z
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq A.continuous B.continuous
  | ih z =>
    induction z using TensorProduct.inductionOn with
    | tmul x y => exact h x y
    | add t u ht hu =>
      simp only [Completion.coe_add, map_add, ht, hu]

/-- The true completed tensor product of the given unitary/isometric maps
preserves the joint inner product. -/
theorem tensor_isometric (A : F →ₗᵢ[ℂ] F) (B : R →ₗᵢ[ℂ] R)
    (x y : Joint F R) :
    ⟪tensorOp A.toContinuousLinearMap B.toContinuousLinearMap x,
        tensorOp A.toContinuousLinearMap B.toContinuousLinearMap y⟫_ℂ = ⟪x,y⟫_ℂ := by
  let iso := (TensorProduct.mapIsometry A B).completion
  have he : iso.toContinuousLinearMap = tensorOp A.toContinuousLinearMap B.toContinuousLinearMap := by
    apply joint_ext
    intro u v
    rw [tensorOp_pure, LinearIsometry.coe_toContinuousLinearMap, pure, LinearIsometry.completion_apply_coe]
    rfl
  rw [← he]
  exact iso.inner_map_map x y

/-- Right and left slot insertion maps in the completed product. -/
def insert (a : R) : F →L[ℂ] Joint F R :=
  LinearMap.mkContinuous (Completion.toComplL.toLinearMap.comp ((TensorProduct.mk ℂ F R).flip a))
    ‖a‖ (fun x => by simp [mul_comm])

def insertR (x : F) : R →L[ℂ] Joint F R :=
  LinearMap.mkContinuous (Completion.toComplL.toLinearMap.comp (TensorProduct.mk ℂ F R x))
    ‖x‖ (fun a => by simp)

@[simp] theorem insert_apply (a : R) (x : F) : insert a x = pure x a := rfl
@[simp] theorem insertR_apply (x : F) (a : R) : insertR x a = pure x a := rfl

/-- Insertion is operator-norm bounded as a function of the reserve vector. -/
def insertL : R →L[ℂ] (F →L[ℂ] Joint F R) :=
  LinearMap.mkContinuous
    { toFun := insert
      map_add' := fun a b => by ext x; simp [pure, TensorProduct.tmul_add, Completion.coe_add]
      map_smul' := fun c a => by ext x; simp [pure, TensorProduct.tmul_smul] }
    1 (fun a => by
      rw [one_mul]
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      simp [pure, mul_comm])

@[simp] theorem insertL_apply (a : R) : (insertL (F:=F) a) = insert a := rfl

variable [CompleteSpace F]

/-- The actual operator-valued partial matrix element. -/
def compress (U : Op (Joint F R)) (a b : R) : Op F :=
  (insert a).adjoint.comp (U.comp (insert b))

theorem inner_compress (U : Op (Joint F R)) (a b : R) (x y : F) :
    ⟪x, compress U a b y⟫_ℂ = ⟪pure x a, U (pure y b)⟫_ℂ := by
  simpa only [compress, ContinuousLinearMap.comp_apply, insert_apply] using
    ContinuousLinearMap.adjoint_inner_right (insert a) x (U (insert b y))

/-- Time maps are genuine unitary groups on each factor. The separated
energy premise is represented by commutation with their product group,
not by a formal equality of unbounded operators on unspecified domains. -/
structure TimeGroup (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  shift : ℝ → F ≃ₗᵢ[ℂ] F
  zero : shift 0 = LinearIsometryEquiv.refl ℂ F
  add : ∀ s t x, shift (s+t) x = shift s (shift t x)
  neg : ∀ t, shift (-t) = (shift t).symm

def timeOp (T : TimeGroup F) (t : ℝ) : Op F :=
  (T.shift t).toLinearIsometry.toContinuousLinearMap

omit [CompleteSpace F] in
@[simp] theorem timeOp_apply (T : TimeGroup F) (t : ℝ) (x : F) :
    timeOp T t x = T.shift t x := rfl

def translate (T : TimeGroup F) (t : ℝ) (A : Op F) : Op F :=
  timeOp T t * A * timeOp T (-t)

def separated (TF : TimeGroup F) (TR : TimeGroup R) (U : Op (Joint F R)) : Prop :=
  ∀ t, Commute U (tensorOp (timeOp TF t) (timeOp TR t))

/-- Actual compression covariance from exact commutation with the product of
field and reserve time groups. Both reserve vectors evolve forward since
the bra argument is conjugated. -/
theorem compression_covariance (TF : TimeGroup F) (TR : TimeGroup R)
    (U : Op (Joint F R)) (hU : separated TF TR U) (t : ℝ) (a b : R) :
    translate TF t (compress U a b) = compress U (TR.shift t a) (TR.shift t b) := by
  ext y
  apply ext_inner_left ℂ
  intro x
  let Ft := TF.shift t
  let Fmt := TF.shift (-t)
  have hi (x : F) : Ft (Fmt x) = x := by dsimp [Ft, Fmt]; rw [TF.neg, LinearIsometryEquiv.apply_symm_apply]
  have hstep (w : F) : ⟪x, Ft w⟫_ℂ = ⟪Fmt x, w⟫_ℂ := by
    simpa only [hi] using (Ft.inner_map_map (Fmt x) w)
  change ⟪x, Ft (compress U a b (Fmt y))⟫_ℂ = _
  rw [hstep, inner_compress, inner_compress]
  have hcomm (z : Joint F R) :
      tensorOp (timeOp TF t) (timeOp TR t) (U z) =
        U (tensorOp (timeOp TF t) (timeOp TR t) z) :=
    DFunLike.congr_fun (hU t).eq.symm z
  have hh := tensor_isometric (TF.shift t).toLinearIsometry (TR.shift t).toLinearIsometry
    (pure (Fmt x) a) (U (pure (Fmt y) b))
  change ⟪tensorOp (timeOp TF t) (timeOp TR t) (pure (Fmt x) a),
      tensorOp (timeOp TF t) (timeOp TR t) (U (pure (Fmt y) b))⟫_ℂ = _ at hh
  rw [hcomm, tensorOp_pure, tensorOp_pure, timeOp_apply, timeOp_apply,
    timeOp_apply, timeOp_apply] at hh
  change ⟪pure (Ft (Fmt x)) _, U (pure (Ft (Fmt y)) _)⟫_ℂ = _ at hh
  simpa only [hi] using hh.symm

#print axioms tensor_isometric
#print axioms inner_compress
#print axioms compression_covariance

variable [CompleteSpace R]

/-- Bounded-energy support means membership in a closed spectral slice
on which the true evolution restricts to the bounded operator exponential.
The cutoff space is not required to be finite-dimensional or a discrete sum.
Existence of such slices for a particular unbounded Hamiltonian is spectral
input and is not silently presumed from time-translation invariance alone. -/
def BoundedEnergy (T : TimeGroup R) (a : R) : Prop :=
  ∃ (S : Submodule ℂ R), IsClosed (S : Set R) ∧
    ∃ (H : Op S) (v : S), (v:R) = a ∧
    ∀ t : ℝ, T.shift t a = ((NormedSpace.exp ((t:ℂ) • (Complex.I • H)) v : S) : R)

private theorem exp_linear_entire {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (B : Op V) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => NormedSpace.exp (w • B)) z := by
  let l : ℂ →L[ℂ] Op V := (ContinuousLinearMap.id ℂ ℂ).smulRight B
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) (l z)).comp (l.analyticAt z)

/-- Applying adjoint twice, on input and output spaces, is complex-linear;
this turns the conjugate-linear bra into a genuine entire path. -/
private def twoAdjoints {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [CompleteSpace S] (L : Op S →L[ℂ] (F →L[ℂ] Joint F R)) :
    Op S →L[ℂ] (Joint F R →L[ℂ] F) :=
  ⟨{ toFun := fun X => (L X.adjoint).adjoint
     map_add' := fun X Y => by simp
     map_smul' := fun z X => by simp [map_smulₛₗ] },
    (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=F) (F:=Joint F R)).continuous.comp
      (L.continuous.comp (ContinuousLinearMap.adjoint (𝕜:=ℂ) (E:=S) (F:=S)).continuous)⟩

private theorem adjoint_exp_real {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (B : Op V) (t : ℝ) :
    (NormedSpace.exp ((t:ℂ) • B)).adjoint = NormedSpace.exp ((t:ℂ) • B.adjoint) := by
  change star (NormedSpace.exp ((t:ℂ) • B)) = NormedSpace.exp ((t:ℂ) • star B)
  rw [NormedSpace.star_exp, star_smul]
  simp

private theorem postcomp_analytic {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : X →L[ℂ] Y) (g : ℂ → X) (z : ℂ) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w => L (g w)) z :=
  (L.analyticAt (g z)).comp hg

set_option backward.isDefEq.respectTransparency false in
/-- The full bounded-operator matrix element has an entire complex
continuation, not only a scalar pointwise differentiability assertion. -/
theorem entire_compressed_orbit (T : TimeGroup R) (U : Op (Joint F R)) (a b : R)
    (ha : BoundedEnergy T a) (hb : BoundedEnergy T b) :
    ∃ Z : ℂ → Op F, AnalyticOnNhd ℂ Z univ ∧
      ∀ t : ℝ, Z (t:ℂ) = compress U (T.shift t a) (T.shift t b) := by
  obtain ⟨SA, hSA, HA, va, hva, ha⟩ := ha
  obtain ⟨SB, hSB, HB, vb, hvb, hb⟩ := hb
  let : IsClosed (SA : Set R) := hSA
  let : IsClosed (SB : Set R) := hSB
  let BA : Op SA := Complex.I • HA
  let BB : Op SB := Complex.I • HB
  let la : Op SA →L[ℂ] (F →L[ℂ] Joint F R) :=
    insertL.comp (SA.subtypeL.comp (ContinuousLinearMap.apply ℂ SA va))
  let lb : Op SB →L[ℂ] (F →L[ℂ] Joint F R) :=
    insertL.comp (SB.subtypeL.comp (ContinuousLinearMap.apply ℂ SB vb))
  let za (z : ℂ) := twoAdjoints la (NormedSpace.exp (z • BA.adjoint))
  let zb (z : ℂ) := lb (NormedSpace.exp (z • BB))
  let Z (z : ℂ) : Op F := (za z).comp (U.comp (zb z))
  refine ⟨Z, ?_, ?_⟩
  · intro z _
    have hA : AnalyticAt ℂ za z := by
      exact postcomp_analytic (X := Op SA) (Y := Joint F R →L[ℂ] F)
        (twoAdjoints la) _ z (exp_linear_entire BA.adjoint z)
    have hB : AnalyticAt ℂ zb z := by
      exact postcomp_analytic (X := Op SB) (Y := F →L[ℂ] Joint F R)
        lb _ z (exp_linear_entire BB z)
    have hC : AnalyticAt ℂ (fun w => U.comp (zb w)) z :=
      postcomp_analytic (X := F →L[ℂ] Joint F R) (Y := F →L[ℂ] Joint F R)
        (ContinuousLinearMap.compL ℂ F (Joint F R) (Joint F R) U) zb z hB
    exact ((ContinuousLinearMap.compL ℂ F (Joint F R) F).analyticAt_bilinear
      (za z,U.comp (zb z))).comp₂ hA hC
  · intro t
    have hbra : za t = (insert (T.shift t a)).adjoint := by
      dsimp [za, twoAdjoints]
      change (la (NormedSpace.exp ((t:ℂ) • BA.adjoint)).adjoint).adjoint = _
      rw [← adjoint_exp_real BA t, ContinuousLinearMap.adjoint_adjoint, ha t]
      rfl
    have hket : zb t = insert (T.shift t b) := by
      rw [hb t]
      rfl
    exact congrArg₂ (fun A B : _ => A.comp (U.comp B)) hbra hket

/-- Separated-energy conservation makes the translated compressor
real-analytic on the whole time axis, for exactly the bounded-energy vectors. -/
theorem analytic_translated_compression (TF : TimeGroup F) (TR : TimeGroup R)
    (U : Op (Joint F R)) (hU : separated TF TR U) (a b : R)
    (ha : BoundedEnergy TR a) (hb : BoundedEnergy TR b) :
    AnalyticOnNhd ℝ (fun t => translate TF t (compress U a b)) univ := by
  obtain ⟨Z,hz,hEq⟩ := entire_compressed_orbit TR U a b ha hb
  intro t _
  have hZ : AnalyticAt ℝ (fun q : ℝ => Z (q:ℂ)) t :=
    ((hz (t:ℂ) (mem_univ _)).restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt t)
  apply hZ.congr
  filter_upwards with u
  rw [compression_covariance TF TR U hU, hEq]

#print axioms entire_compressed_orbit
#print axioms analytic_translated_compression

omit [CompleteSpace F] [CompleteSpace R] in
private theorem joint_inner_ext {w z : Joint F R}
    (h : ∀ x a, ⟪pure x a, w⟫_ℂ = ⟪pure x a, z⟫_ℂ) : w = z := by
  apply ext_inner_left ℂ
  intro v
  induction v using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v =>
    induction v using TensorProduct.inductionOn with
    | tmul x a => exact h x a
    | add t u ht hu => simp only [Completion.coe_add, inner_add_left, ht, hu]

omit [CompleteSpace F] [CompleteSpace R] in
@[simp] private theorem tensorOp_one :
    tensorOp (1 : Op F) (1 : Op R) = 1 := by
  apply joint_ext
  intro x a
  simp

omit [CompleteSpace F] [CompleteSpace R] in
private theorem tensorOp_mul (A C : Op F) (B D : Op R) :
    tensorOp (A*C) (B*D) = tensorOp A B * tensorOp C D := by
  apply joint_ext
  intro x a
  simp [mul_apply_eq_comp]

private theorem tensorOp_adj (A : Op F) (B : Op R) :
    (tensorOp A B).adjoint = tensorOp A.adjoint B.adjoint := by
  apply joint_ext
  intro y b
  apply joint_inner_ext
  intro x a
  rw [ContinuousLinearMap.adjoint_inner_right, tensorOp_pure, tensorOp_pure, inner_pure,
    inner_pure, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]

/-- Compression of a joint operator commuting with a field operation
commutes with the field operation. No matrix dimension assumption. -/
theorem compression_preserves_locality (U : Op (Joint F R)) (B : Op F) (a b : R)
    (h : Commute U (tensorOp B (1 : Op R))) : Commute (compress U a b) B := by
  show compress U a b * B = B * compress U a b
  ext y
  apply ext_inner_left ℂ
  intro x
  change ⟪x, compress U a b (B y)⟫_ℂ = ⟪x, B (compress U a b y)⟫_ℂ
  rw [inner_compress, ← ContinuousLinearMap.adjoint_inner_left B, inner_compress]
  calc
    ⟪pure x a, U (pure (B y) b)⟫_ℂ =
        ⟪pure x a, U (tensorOp B (1 : Op R) (pure y b))⟫_ℂ := by simp
    _ = ⟪pure x a, tensorOp B (1 : Op R) (U (pure y b))⟫_ℂ :=
      congrArg (fun w => ⟪pure x a, w⟫_ℂ) (DFunLike.congr_fun h.eq (pure y b))
    _ = _ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, tensorOp_adj]
      simp

omit [CompleteSpace F] in
private theorem timeOp_inverse (T : TimeGroup F) (t : ℝ) :
    timeOp T (-t) * timeOp T t = 1 ∧ timeOp T t * timeOp T (-t) = 1 := by
  constructor <;> ext x <;> simp [mul_apply_eq_comp, T.neg]

omit [CompleteSpace F] in
private theorem translate_mul (T : TimeGroup F) (t : ℝ) (A B : Op F) :
    translate T t (A*B) = translate T t A * translate T t B := by
  unfold translate
  calc
    timeOp T t * (A*B) * timeOp T (-t) =
        timeOp T t * A * (timeOp T (-t) * timeOp T t) * B * timeOp T (-t) := by
      simp [(timeOp_inverse T t).1, mul_assoc]
    _ = _ := by simp [mul_assoc]

omit [CompleteSpace F] in
private theorem translate_cancel (T : TimeGroup F) (t : ℝ) (A : Op F) :
    translate T t (translate T (-t) A) = A := by
  unfold translate
  rw [neg_neg]
  calc
    timeOp T t * (timeOp T (-t) * A * timeOp T t) * timeOp T (-t) =
        (timeOp T t * timeOp T (-t)) * A * (timeOp T t * timeOp T (-t)) := by
      simp [mul_assoc]
    _ = _ := by simp [(timeOp_inverse T t).2]

omit [CompleteSpace F] in
private theorem commute_translates (T : TimeGroup F) (t : ℝ) (A B : Op F) :
    Commute (translate T (-t) A) B ↔ Commute A (translate T t B) := by
  constructor
  · intro h
    have e := congrArg (translate T t) h.eq
    rwa [translate_mul, translate_mul, translate_cancel] at e
  · intro h
    have e := congrArg (translate T (-t)) h.eq
    have hh : translate T (-t) (translate T t B) = B := by
      simpa only [neg_neg] using translate_cancel T (-t) B
    rwa [translate_mul, translate_mul, hh] at e

/-- Strict localization is needed only for translates in some neighborhood of
zero, for each observable of the smaller exterior region. Applying the existing
Detector tube/irreducibility premise now scalarizes the true compression. -/
theorem scalar_compression_of_locality (TF : TimeGroup F) (TR : TimeGroup R)
    (U : Op (Joint F R)) (hU : separated TF TR U) (W : Set (Op F))
    (tube : Detector.ScalarTube (translate TF) W)
    (hloc : ∀ B ∈ W, ∀ᶠ t in 𝓝 (0:ℝ),
      Commute U (tensorOp (translate TF t B) (1 : Op R)))
    (a b : R) (ha : BoundedEnergy TR a) (hb : BoundedEnergy TR b) :
    ∃ z : ℂ, compress U a b = z • (1 : Op F) := by
  apply tube
  intro t B hB
  let A := compress U a b
  have hA := analytic_translated_compression TF TR U hU a b ha hb
  have hAn : AnalyticOnNhd ℝ (fun q => Detector.fieldComm (translate TF (-q) A) B) univ := by
    intro q _
    have hF : AnalyticAt ℝ (fun p : ℝ => translate TF (-p) A) q :=
      (hA (-q) (mem_univ _)).comp (by fun_prop)
    unfold Detector.fieldComm
    exact (hF.mul analyticAt_const).sub (analyticAt_const.mul hF)
  have hNear : (fun q => Detector.fieldComm (translate TF (-q) A) B) =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
    filter_upwards [hloc B hB] with q hq
    have hn := (commute_translates TF q A B).2 (compression_preserves_locality U _ a b hq)
    exact sub_eq_zero.mpr hn.eq
  have hGlobal := hAn.eq_of_eventuallyEq (g := fun _ : ℝ => (0 : Op F)) analyticOnNhd_const hNear
  exact (commute_translates TF t A B).1 (sub_eq_zero.mp (congrFun hGlobal t))

/-- Reconstruct the reserve factor from rank-one coefficients on the
completed product. Scalarity on a dense set of reserve vectors suffices. -/
theorem rank_one_reconstruct (U : Op (Joint F R)) (S : Set R) (hd : Dense S)
    (e : F) (he : ‖e‖ = 1)
    (hs : ∀ a ∈ S, ∀ b ∈ S, ∃ z : ℂ, compress U a b = z • (1 : Op F)) :
    ∃ V : Op R, U = tensorOp (1 : Op F) V := by
  let V : Op R := (insertR e).adjoint.comp (U.comp (insertR e))
  have hee : ⟪e,e⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, he]
  have hi (a b : R) : ⟪a,V b⟫_ℂ = ⟪pure e a, U (pure e b)⟫_ℂ := by
    simpa only [V, ContinuousLinearMap.comp_apply, insertR_apply] using
      ContinuousLinearMap.adjoint_inner_right (insertR e) a (U (insertR e b))
  have hc (x y : F) (a : R) (ha : a ∈ S) (b : R) (hb : b ∈ S) :
      ⟪pure x a, U (pure y b)⟫_ℂ = ⟪x,y⟫_ℂ * ⟪pure e a, U (pure e b)⟫_ℂ := by
    obtain ⟨c,hc⟩ := hs a ha b hb
    rw [← inner_compress, ← inner_compress, hc]
    simp only [smul_apply, one_apply_eq_self, inner_smul_right, hee, mul_one]
    exact mul_comm c _
  have heq (x y : F) (a b : R) :
      ⟪pure x a, U (pure y b)⟫_ℂ = ⟪x,y⟫_ℂ * ⟪pure e a, U (pure e b)⟫_ℂ := by
    have hfirst (a : R) (ha : a ∈ S) :
        EqOn (fun b => ⟪pure x a, U (pure y b)⟫_ℂ)
             (fun b => ⟪x,y⟫_ℂ * ⟪pure e a, U (pure e b)⟫_ℂ) S :=
      fun b hb => hc x y a ha b hb
    have hone (a : R) (ha : a ∈ S) :
        ⟪pure x a, U (pure y b)⟫_ℂ = ⟪x,y⟫_ℂ * ⟪pure e a, U (pure e b)⟫_ℂ := by
      have hh := (hfirst a ha).closure (by simp only [← insertR_apply]; fun_prop)
        (by simp only [← insertR_apply]; fun_prop)
      exact hh (hd b)
    have hh : EqOn (fun a => ⟪pure x a, U (pure y b)⟫_ℂ)
          (fun a => ⟪x,y⟫_ℂ * ⟪pure e a, U (pure e b)⟫_ℂ) S := fun a ha => hone a ha
    exact (hh.closure (by simp only [← insertR_apply]; fun_prop)
      (by simp only [← insertR_apply]; fun_prop)) (hd a)
  refine ⟨V, ?_⟩
  apply joint_ext
  intro y b
  apply joint_inner_ext
  intro x a
  rw [tensorOp_pure]
  change ⟪pure x a, U (pure y b)⟫_ℂ = ⟪pure x a, pure y (V b)⟫_ℂ
  rw [inner_pure, hi]
  exact heq x y a b

omit [CompleteSpace F] [CompleteSpace R] in
private theorem tensor_one_injective (e : F) (he : ‖e‖ = 1) :
    Function.Injective (tensorOp (1 : Op F) : Op R → Op (Joint F R)) := by
  intro V W h
  ext a
  apply ext_inner_left ℂ
  intro b
  have eq := congrArg (fun A : Op (Joint F R) => ⟪pure e b, A (pure e a)⟫_ℂ) h
  simpa [inner_self_eq_norm_sq_to_K, he] using eq

/-- Passing to the actual unitary reserve factor preserves both unitary
identities, not only an isometry or its finite-energy matrix elements. -/
theorem reserve_factor_unitary (e : F) (he : ‖e‖ = 1)
    (U : Op (Joint F R)) (V : Op R) (h : U = tensorOp (1 : Op F) V)
    (hu : U ∈ unitary (Op (Joint F R))) : V ∈ unitary (Op R) := by
  have hf := tensor_one_injective (R:=R) e he
  rw [h, Unitary.mem_iff] at hu
  rw [Unitary.mem_iff]
  constructor
  · apply hf
    calc
      tensorOp (1 : Op F) (star V*V) = tensorOp (1 : Op F) (star V)*tensorOp (1 : Op F) V := by
        simpa only [one_mul] using tensorOp_mul (1 : Op F) 1 (star V) V
      _ = 1 := by
        have h₁ := hu.1
        change (tensorOp (1 : Op F) V).adjoint * tensorOp (1 : Op F) V = 1 at h₁
        change tensorOp (1 : Op F) V.adjoint * tensorOp (1 : Op F) V = 1
        simpa [tensorOp_adj] using h₁
      _ = tensorOp (1 : Op F) (1 : Op R) := tensorOp_one.symm
  · apply hf
    calc
      tensorOp (1 : Op F) (V*star V) = tensorOp (1 : Op F) V * tensorOp (1 : Op F) (star V) := by
        simpa only [one_mul] using tensorOp_mul (1 : Op F) 1 V (star V)
      _ = 1 := by
        have h₂ := hu.2
        change tensorOp (1 : Op F) V * (tensorOp (1 : Op F) V).adjoint = 1 at h₂
        change tensorOp (1 : Op F) V * tensorOp (1 : Op F) V.adjoint = 1
        simpa [tensorOp_adj] using h₂
      _ = tensorOp (1 : Op F) (1 : Op R) := tensorOp_one.symm

/-- Part V localization no-go. The field and reserve form the actual completed
Hilbert tensor product; dense bounded-energy vectors, local exterior persists
for a short time, and the physical tube/irreducibility property are explicit. -/
theorem no_local_separated_switch (TF : TimeGroup F) (TR : TimeGroup R)
    (U : Op (Joint F R)) (hUnitary : U ∈ unitary (Op (Joint F R)))
    (hU : separated TF TR U) (W : Set (Op F)) (e : F) (he : ‖e‖ = 1)
    (tube : Detector.ScalarTube (translate TF) W)
    (hDense : Dense {a : R | BoundedEnergy TR a})
    (hloc : ∀ B ∈ W, ∀ᶠ t in 𝓝 (0:ℝ),
      Commute U (tensorOp (translate TF t B) (1 : Op R))) :
    ∃ V : Op R, V ∈ unitary (Op R) ∧ U = tensorOp (1 : Op F) V := by
  obtain ⟨V,hV⟩ := rank_one_reconstruct U _ hDense e he (fun a ha b hb =>
    scalar_compression_of_locality TF TR U hU W tube hloc a b ha hb)
  exact ⟨V, reserve_factor_unitary e he U V hV hUnitary, hV⟩

#print axioms compression_preserves_locality
#print axioms scalar_compression_of_locality
#print axioms rank_one_reconstruct
#print axioms reserve_factor_unitary
#print axioms no_local_separated_switch

end
end SAQG.Release.LocalSwitch
