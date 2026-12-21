import Gravity.Section09ForwardQuadratic

/-! The metric slot of the forward residual is no longer an independent
function for estimates: substitute the original induced metric of actual
material histories into its affine raw first-jet expression. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Matrix Set
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingLaboratory movingU movingInv

abbrev RawNativeMetricJet (H : Type*) :=
  (MovingInput × (MovingInput × MovingInput)) × (H × ((Fin 4→Fin 4→ℝ)×ℝ))

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def nativeRawMetricJetValue (p : ChartParameters) (a : RawNativeMetricJet H) : ℝ :=
  targetPair p.κ
    (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) a.1.2.1 a.1.1)
    (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) a.1.2.2 a.1.1)

def nativeRawForwardMetric (p : ChartParameters) (χ : H→ℝ) (h : H→MaterialSmallMatrix)
    (i j : Fin 4) (a : RawNativeMetricJet H) : ℝ :=
  physicalForwardJetResidual χ h i j (a.2.1,a.2.2.1,nativeRawMetricJetValue p a,a.2.2.2)

def actualNativeRawFirstJet
    (X : H→MovingInput) (φ : H→H) (b : H→MaterialSmallMatrix)
    (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ) (q : H) (i j : Fin 4) : RawNativeMetricJet H :=
  ((X q,fderiv ℝ X q (d i),fderiv ℝ X q (d j)),
    φ q,(fun a k=>actualMaterialCoordinateJacobian φ d e q a k),b q i j)

theorem original_native_raw_jet_metric_is_actual_induced_gram
    (p : ChartParameters) (X : H→MovingInput) (φ : H→H) (b : H→MaterialSmallMatrix)
    (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ) (q : H) (i j : Fin 4)
    (hX : DifferentiableAt ℝ X q)
    (hL : ∀ a,DifferentiableAt ℝ (fun x=>movingLaboratory p x a) (X q))
    (hU : DifferentiableAt ℝ (movingU p) (X q)) :
    nativeRawMetricJetValue p (actualNativeRawFirstJet X φ b d e q i j) =
      inducedGram p.κ (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) (d i) (d j) q := by
  have V (k : Fin 4) :
      targetVelocity (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) (d k) q =
      targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (fderiv ℝ X q (d k)) (X q) := by
    apply Prod.ext
    · funext a
      change fderiv ℝ (fun x=>movingLaboratory p (X x) a) q (d k) =
        fderiv ℝ (fun x=>movingLaboratory p x a) (X q) (fderiv ℝ X q (d k))
      have D := (hL a).hasFDerivAt.comp q hX.hasFDerivAt
      exact congrArg (fun L : H→L[ℝ]ℝ=>L (d k)) D.fderiv
    · change movingInv p (X q) * fderiv ℝ (movingU p∘X) q (d k) =
        movingInv p (X q) * fderiv ℝ (movingU p) (X q) (fderiv ℝ X q (d k))
      rw [((hU.hasFDerivAt).comp q hX.hasFDerivAt).fderiv]
      rfl
  simp only [nativeRawMetricJetValue,actualNativeRawFirstJet,inducedGram,V]

theorem original_native_forward_residual_is_exact_raw_expression
    (p : ChartParameters) (X : H→MovingInput) (φ : H→H) (χ : H→ℝ)
    (h b : H→MaterialSmallMatrix) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ)
    (q : H) (i j : Fin 4)
    (hX : DifferentiableAt ℝ X q)
    (hL : ∀ a,DifferentiableAt ℝ (fun x=>movingLaboratory p x a) (X q))
    (hU : DifferentiableAt ℝ (movingU p) (X q)) :
    let g := fun x=>Matrix.of (fun a k=>inducedGram p.κ
      (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) (d a) (d k) x)
    (nativeTransportedBlend (χ∘φ) g b q-actualMaterialTensorPullback φ d e h q) i j =
      nativeRawForwardMetric p χ h i j (actualNativeRawFirstJet X φ b d e q i j) := by
  intro g
  rw [original_physical_forward_jet_residual_is_literal]
  unfold nativeRawForwardMetric
  rw [original_native_raw_jet_metric_is_actual_induced_gram p X φ b d e q i j hX hL hU]
  rfl

/-- The independent history additions are real pointwise additions; no
degree-two term is concealed in raw first-jet extraction. -/
theorem original_native_raw_first_jet_additive
    (X Y : H→MovingInput) (φ ψ : H→H) (b c : H→MaterialSmallMatrix)
    (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ) (q : H) (i j : Fin 4)
    (hX : DifferentiableAt ℝ X q) (hY : DifferentiableAt ℝ Y q)
    (hφ : DifferentiableAt ℝ φ q) (hψ : DifferentiableAt ℝ ψ q) :
    actualNativeRawFirstJet (X+Y) (φ+ψ) (b+c) d e q i j =
      actualNativeRawFirstJet X φ b d e q i j + actualNativeRawFirstJet Y ψ c d e q i j := by
  unfold actualNativeRawFirstJet actualMaterialCoordinateJacobian
  rw [fderiv_add hX hY,fderiv_add hφ hψ]
  simp [Pi.add_apply,Matrix.add_apply,map_add]
  funext a k
  rfl

private theorem nativeTargetPair_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ : ℝ) (T S : E→Tangent) (q : E)
    (lT : ∀ i,ContDiffAt ℝ ∞ (fun t=>(T t).1 i) q)
    (lS : ∀ i,ContDiffAt ℝ ∞ (fun t=>(S t).1 i) q)
    (mT : ContDiffAt ℝ ∞ (fun t=>(T t).2) q)
    (mS : ContDiffAt ℝ ∞ (fun t=>(S t).2) q) :
    ContDiffAt ℝ ∞ (fun t=>targetPair κ (T t) (S t)) q := by
  let W : M3→L[ℝ]ℝ := (-κ) •
    (Complex.reCLM.comp (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap)
  have C := W.contDiff.contDiffAt.comp q (mT.mul mS)
  have T := (((((lT 0).mul (lS 0)).neg.add ((lT 1).mul (lS 1))).add
      ((lT 2).mul (lS 2))).add ((lT 3).mul (lS 3))).add ((lT 4).mul (lS 4))
  exact T.add C

theorem original_native_raw_jet_metric_smooth
    (p : ChartParameters) (a : RawNativeMetricJet H)
    (fld : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) a.1.1) :
    ContDiffAt ℝ ∞ (nativeRawMetricJetValue p) a := by
  have base : ContDiffAt ℝ ∞ (fun x : RawNativeMetricJet H=>x.1.1) a := contDiff_fst.fst.contDiffAt
  have dir (k : Bool) : ContDiffAt ℝ ∞ (fun x : RawNativeMetricJet H=>
      if k then x.1.2.1 else x.1.2.2) a := by
    cases k
    · exact contDiff_fst.snd.snd.contDiffAt
    · exact contDiff_fst.snd.fst.contDiffAt
  have lab (k : Bool) (i : Fin 5) : ContDiffAt ℝ ∞
      (fun x : RawNativeMetricJet H=>fderiv ℝ (fun y=>movingLaboratory p y i) x.1.1
        (if k then x.1.2.1 else x.1.2.2)) a :=
    (((fld.lab i).fderiv_right (by simp)).comp a base).clm_apply (dir k)
  have compact (k : Bool) : ContDiffAt ℝ ∞
      (fun x : RawNativeMetricJet H=>movingInv p x.1.1*
        fderiv ℝ (movingU p) x.1.1 (if k then x.1.2.1 else x.1.2.2)) a :=
    (fld.inverse.comp a base).mul
      (((fld.compact.fderiv_right (by simp)).comp a base).clm_apply (dir k))
  let T : RawNativeMetricJet H→Tangent := fun x=>
    targetVelocity (movingLaboratory p) (movingU p) (movingInv p) x.1.2.1 x.1.1
  let S : RawNativeMetricJet H→Tangent := fun x=>
    targetVelocity (movingLaboratory p) (movingU p) (movingInv p) x.1.2.2 x.1.1
  have lt (i : Fin 5) : ContDiffAt ℝ ∞ (fun t=>(T t).1 i) a := by
    simpa only [T,targetVelocity,ite_true] using lab true i
  have ls (i : Fin 5) : ContDiffAt ℝ ∞ (fun t=>(S t).1 i) a := by
    simpa only [S,targetVelocity,Bool.false_eq_true,ite_false] using lab false i
  have mt : ContDiffAt ℝ ∞ (fun t=>(T t).2) a := by
    simpa only [T,targetVelocity,lieRate,directionalRate,ite_true] using compact true
  have ms : ContDiffAt ℝ ∞ (fun t=>(S t).2) a := by
    simpa only [S,targetVelocity,lieRate,directionalRate,Bool.false_eq_true,ite_false] using compact false
  exact nativeTargetPair_smooth p.κ T S a lt ls mt ms

theorem original_native_raw_forward_metric_smooth
    (p : ChartParameters) (χ : H→ℝ) (h : H→MaterialSmallMatrix)
    (i j : Fin 4) (a : RawNativeMetricJet H)
    (fld : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) a.1.1)
    (cs : ContDiffAt ℝ ∞ χ a.2.1)
    (hs : ∀ k l,ContDiffAt ℝ ∞ (fun x=>h x k l) a.2.1) :
    ContDiffAt ℝ ∞ (nativeRawForwardMetric p χ h i j) a := by
  have O : ContDiffAt ℝ ∞ (fun x : RawNativeMetricJet H=>x.2.1) a := contDiff_snd.fst.contDiffAt
  have A : ContDiffAt ℝ ∞ (fun x : RawNativeMetricJet H=>χ x.2.1) a := cs.comp a O
  have E : ContDiffAt ℝ ∞ (fun x : RawNativeMetricJet H=>x.2.2.2) a := contDiff_snd.snd.snd.contDiffAt
  have G := original_native_raw_jet_metric_smooth p a fld
  have J (k l : Fin 4) : ContDiffAt ℝ ∞ (fun x : RawNativeMetricJet H=>x.2.2.1 k l) a :=
    ((contDiff_apply_apply ℝ k l).comp contDiff_snd.snd.fst).contDiffAt
  have P : ContDiffAt ℝ ∞
      (fun x : RawNativeMetricJet H=>∑ k,∑ l,x.2.2.1 k i*x.2.2.1 l j*h x.2.1 k l) a := by
    apply ContDiffAt.sum
    intro k _
    apply ContDiffAt.sum
    intro l _
    have hs' : ContDiffAt ℝ ∞ ((fun x=>h x k l) ∘ (fun x : RawNativeMetricJet H=>x.2.1)) a :=
      (hs k l).comp a O
    exact ((J k i).mul (J l j)).mul hs' 
  exact ((A.mul G).add ((contDiffAt_const.sub A).mul E)).sub P

open SAQG.Sections.Gravity.QuietAnalyticMeridian SAQG.Sections.Gravity.QuietMaterialReference

abbrev RawNativeMarkJet := (MovingInput×MovingInput)×(ℝ×ℝ)

def nativeRawForwardMark (p : ChartParameters) (a : RawNativeMarkJet) : ℝ :=
  a.2.1*movingActualMark p a.1+(1-a.2.1)*a.2.2

def actualNativeRawMarkJet (X : H→MovingInput) (dy : H) (χ b : H→ℝ)
    (q : H) : RawNativeMarkJet := ((X q,fderiv ℝ X q dy),χ q,b q)

theorem original_nonzero_compact_angular_mark_jet_smooth
    (p : ChartParameters) (a : RawNativeMarkJet)
    (r : AnalyticAt ℝ (movingRadius p) a.1.1)
    (φ : AnalyticAt ℝ movingAzimuth a.1.1)
    (h : AnalyticAt ℝ (literalMovingHeight p) a.1.1)
    (u : AnalyticAt ℝ (movingU p) a.1.1)
    (v : AnalyticAt ℝ (movingInv p) a.1.1)
    (pos : 0<normSq p.κ (lieRate (movingU p) (movingInv p) a.1.2 a.1.1)) :
    ContDiffAt ℝ ∞ (nativeRawForwardMark p) a := by
  have J : AnalyticAt ℝ (movingActualMark p) a.1 :=
    actual_jet_mark_analytic p.κ (B p.S0 p.d 0) (movingRadius p) movingAzimuth
      (literalMovingHeight p) (movingU p) (movingInv p) a.1 r φ h u v pos
  have D : ContDiffAt ℝ ∞ (fun a : RawNativeMarkJet=>movingActualMark p a.1) a :=
    (J.comp analyticAt_fst).contDiffAt
  have χ : ContDiffAt ℝ ∞ (fun a : RawNativeMarkJet=>a.2.1) a := contDiff_snd.fst.contDiffAt
  have e : ContDiffAt ℝ ∞ (fun a : RawNativeMarkJet=>a.2.2) a := contDiff_snd.snd.contDiffAt
  exact (χ.mul D).add ((contDiffAt_const.sub χ).mul e)

theorem original_native_raw_mark_perturbation_exact
    (p : ChartParameters) (X Y : H→MovingInput) (dy : H)
    (χ b c : H→ℝ) (q : H) (hX : DifferentiableAt ℝ X q) (hY : DifferentiableAt ℝ Y q) :
    let z := actualNativeRawMarkJet X dy χ b q
    let v := actualNativeRawMarkJet Y dy 0 c q
    nativeRawForwardMark p (z+v) =
      χ q*movingActualMark p ((X+Y) q,fderiv ℝ (X+Y) q dy)+(1-χ q)*(b+c) q := by
  intro z v
  have Z : z+v=actualNativeRawMarkJet (X+Y) dy χ (b+c) q := by
    unfold z v actualNativeRawMarkJet
    rw [fderiv_add hX hY]
    simp
  rw [Z]
  rfl

#print axioms original_native_raw_jet_metric_is_actual_induced_gram
#print axioms original_native_forward_residual_is_exact_raw_expression
#print axioms original_native_raw_first_jet_additive
#print axioms original_native_raw_jet_metric_smooth
#print axioms original_native_raw_forward_metric_smooth
#print axioms original_nonzero_compact_angular_mark_jet_smooth
#print axioms original_native_raw_mark_perturbation_exact
end SAQG.Sections.Gravity.MaterialGramConnection
