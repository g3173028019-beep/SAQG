import Gravity.QuietAnalyticChart
import Quantum.MaterialSpatialRank
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Genuine compact left-logarithmic mixed and Gram second-jet identities
for analytic lifted fields, and the exact literal area-height second jet. -/
open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
noncomputable section
set_option maxHeartbeats 850000

section Compact

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def straight (x u : H) (s : ℝ) : H := x+s • u

private theorem straight_deriv (x u : H) : HasDerivAt (straight x u) u 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add x
  change HasDerivAt (straight x u) (1 • u) 0 at h
  simpa only [one_smul] using h

private theorem along_analytic_deriv {U : H→M3} {x : H} (hU : AnalyticAt ℝ U x) (u : H) :
    HasDerivAt (fun s => U (straight x u s)) (fderiv ℝ U x u) 0 := by
  exact hU.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (straight_deriv x u) (by simp [straight])

def directionalRate (U : H→M3) (u : H) (x : H) : M3 := fderiv ℝ U x u

private theorem mixed_partial_deriv {U : H→M3} {x : H} (hU : AnalyticAt ℝ U x) (u v : H) :
    HasDerivAt (fun s => directionalRate U v (straight x u s))
      (fderiv ℝ (fderiv ℝ U) x u v) 0 := by
  have hD := hU.fderiv.differentiableAt.hasFDerivAt
  have hE := (ContinuousLinearMap.applyₗ M3 (RingHom.id ℝ) v).hasFDerivAt.comp x hD
  exact hE.comp_hasDerivAt_of_eq 0 (straight_deriv x u) (by simp [straight])

private theorem multiply_inverse_derivative {U C : ℝ→M3} {dU dC : M3} {s : ℝ}
    (hU : HasDerivAt U dU s) (hC : HasDerivAt C dC s)
    (hleft : ∀ᶠ z in 𝓝 s, C z*U z=1) (hright : U s*C s=1) :
    dC=-(C s*dU*C s) := by
  have he : (fun _ : ℝ => (1:M3)) =ᶠ[𝓝 s] fun t => C t*U t := by
    filter_upwards [hleft] with z hz using hz.symm
  have hprod := ((hC.fun_mul hU).congr_of_eventuallyEq he).unique
    (hasDerivAt_const s (1:M3))
  have hz : dC*U s=-(C s*dU) := eq_neg_of_add_eq_zero_left hprod
  calc
    dC=(dC*U s)*C s := by rw [Matrix.mul_assoc,hright,Matrix.mul_one]
    _=-(C s*dU*C s) := by rw [hz,Matrix.neg_mul]

/-- Derivative of the actual left-logarithmic rate, using the genuine
left/right inverse of the matrix field instead of an assumed connection row. -/
theorem actual_left_log_rate {U C V : ℝ→M3} {dU dC dV : M3} {s : ℝ}
    (hU : HasDerivAt U dU s) (hC : HasDerivAt C dC s) (hV : HasDerivAt V dV s)
    (hleft : ∀ᶠ z in 𝓝 s, C z*U z=1) (hright : U s*C s=1) :
    HasDerivAt (fun z => C z*V z) (C s*dV-(C s*dU)*(C s*V s)) s := by
  have hI := multiply_inverse_derivative hU hC hleft hright
  have hh := hC.fun_mul hV
  rw [hI] at hh
  have hMove : -(C s*dU*C s)*V s+C s*dV = C s*dV-(C s*dU)*(C s*V s) := by
    noncomm_ring
  rw [hMove] at hh
  exact hh

def lieRate (U C : H→M3) (u : H) (x : H) : M3 := C x*directionalRate U u x

def mixedLogRate (U C : H→M3) (u v : H) (x : H) : M3 :=
  opVelocity (fun s => lieRate U C v (straight x u s)) 0

theorem genuine_mixed_log_rate (U C : H→M3) (x u v : H)
    (hU : AnalyticAt ℝ U x) (hC : AnalyticAt ℝ C x)
    (hInv : ∀ᶠ q in 𝓝 x, C q*U q=1) :
    mixedLogRate U C u v x =
      C x*(fderiv ℝ (fderiv ℝ U) x u v)-lieRate U C u x*lieRate U C v x := by
  have ht : Tendsto (straight x u) (𝓝 0) (𝓝 x) := by
    simpa [straight] using (straight_deriv x u).continuousAt.tendsto
  have hI : ∀ᶠ s in 𝓝 (0:ℝ), C (straight x u s)*U (straight x u s)=1 :=
    ht.eventually hInv
  have hi : U x*C x=1 := mul_eq_one_comm.mp hInv.self_of_nhds
  have hi0 : U (straight x u 0)*C (straight x u 0)=1 := by simpa [straight] using hi
  have h := (actual_left_log_rate (along_analytic_deriv hU u) (along_analytic_deriv hC u)
    (mixed_partial_deriv hU u v) hI hi0).deriv
  change mixedLogRate U C u v x = _ at h
  simpa [straight,lieRate,directionalRate] using h

/-- Maurer–Cartan at the actual mixed jet. Mixed ordinary derivatives commute
by analyticity; this is not an independent derivative hypothesis. -/
theorem actual_analytic_Maurer_Cartan (U C : H→M3) (x u v : H)
    (hU : AnalyticAt ℝ U x) (hC : AnalyticAt ℝ C x)
    (hInv : ∀ᶠ q in 𝓝 x, C q*U q=1) :
    mixedLogRate U C u v x-mixedLogRate U C v u x= -(bracket (lieRate U C u x) (lieRate U C v x)) := by
  have hs : ContDiffAt ℝ ω U x := hU.contDiffAt
  have hm := hs.isSymmSndFDerivAt_of_omega.eq u v
  rw [genuine_mixed_log_rate U C x u v hU hC hInv,
    genuine_mixed_log_rate U C x v u hU hC hInv]
  have hEq := congrArg (fun K : M3 => C x*K) hm
  erw [hEq]
  unfold bracket
  have cancel (D X Y : M3) : D-X-(D-Y) = -(X-Y) := by abel
  exact cancel _ _ _

def compactCovRate (J V dV : M3) : M3 := dV+(1/2:ℝ) • bracket J V

theorem actual_compact_torsion_free (U C : H→M3) (x u v : H)
    (hU : AnalyticAt ℝ U x) (hC : AnalyticAt ℝ C x)
    (hInv : ∀ᶠ q in 𝓝 x, C q*U q=1) :
    compactCovRate (lieRate U C u x) (lieRate U C v x) (mixedLogRate U C u v x) =
    compactCovRate (lieRate U C v x) (lieRate U C u x) (mixedLogRate U C v u x) := by
  have hm := actual_analytic_Maurer_Cartan U C x u v hU hC hInv
  have he : bracket (lieRate U C v x) (lieRate U C u x) =
      -(bracket (lieRate U C u x) (lieRate U C v x)) := by unfold bracket; abel
  rw [compactCovRate,compactCovRate,he,smul_neg]
  have h := congrArg (fun z : M3 => z + mixedLogRate U C v u x) hm
  simp only [sub_add_cancel] at h
  rw [h]
  module

private theorem bracket_commutator (X Y V : M3) :
    bracket X (bracket Y V)-bracket Y (bracket X V)=bracket (bracket X Y) V := by
  unfold bracket
  noncomm_ring

theorem curvature_at_actual_compact_jet (U C : H→M3) (x u v : H) (V : M3)
    (hU : AnalyticAt ℝ U x) (hC : AnalyticAt ℝ C x)
    (hInv : ∀ᶠ q in 𝓝 x, C q*U q=1) :
    let X := lieRate U C u x
    let Y := lieRate U C v x
    (1/2:ℝ) • bracket (mixedLogRate U C u v x-mixedLogRate U C v u x) V+
      (1/4:ℝ) • (bracket X (bracket Y V)-bracket Y (bracket X V)) =
      (-1/4:ℝ) • bracket (bracket X Y) V := by
  dsimp only
  rw [actual_analytic_Maurer_Cartan U C x u v hU hC hInv,bracket_commutator]
  have hn (B : M3) : bracket (-B) V=-(bracket B V) := by
    unfold bracket
    noncomm_ring
  rw [hn,smul_neg]
  module

end Compact

section SourceCompact

open SAQG.Sections.Gravity.QuietAnalyticChart

def movingCompactInv (κ k y : ℝ) (R : M3) (Zc zbar θ χ : ℝ) : M3 :=
  GInv (k*zbar+χ) θ (k*zbar-χ)*E (T0 κ) (-Zc)*E R (-1)*P0Inverse y

theorem exact_moving_compact_inverse (κ k y : ℝ) (R : M3) (Zc zbar θ χ : ℝ) :
    movingCompactInv κ k y R Zc zbar θ χ*movingRegisteredCompact κ k y R Zc zbar θ χ=1 := by
  have hR : NormedSpace.exp R = E R 1 := by simp [E]
  have hg := mul_eq_one_comm.mp (G_inverse (k*zbar+χ) θ (k*zbar-χ))
  simp only [movingCompactInv,movingRegisteredCompact,hR,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P0Inverse y) (P0 y),(actual_inverse y).1,Matrix.one_mul,
    ← Matrix.mul_assoc (E R (-1)) (E R 1),E_cancel',Matrix.one_mul,
    ← Matrix.mul_assoc (E (T0 κ) (-Zc)) (E (T0 κ) Zc),E_cancel',Matrix.one_mul,hg]

private theorem analytic_E_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {q : P} {f : P→ℝ} (A : M3) (hf : AnalyticAt ℝ f q) :
    AnalyticAt ℝ (fun p=>E A (f p)) q := by
  have hl : AnalyticAt ℝ (fun p : P=>f p • A) q :=
    hf.smul (analyticAt_const : AnalyticAt ℝ (fun _ : P=>A) q)
  exact AnalyticAt.comp (f:=fun p : P=>f p • A)
    (NormedSpace.exp_analytic (𝕂:=ℝ) (f q • A)) hl

theorem registered_inverse_analytic {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {q : P} (κ k : ℝ) {y Zc zbar θ χ : P→ℝ} {R : P→M3}
    (hy : AnalyticAt ℝ y q) (hR : AnalyticAt ℝ R q)
    (hZ : AnalyticAt ℝ Zc q) (hz : AnalyticAt ℝ zbar q)
    (hθ : AnalyticAt ℝ θ q) (hχ : AnalyticAt ℝ χ q) :
    AnalyticAt ℝ (fun w => movingCompactInv κ k (y w) (R w) (Zc w) (zbar w) (θ w) (χ w)) q := by
  have hK : AnalyticAt ℝ (fun w => k*zbar w) q :=
    (analyticAt_const : AnalyticAt ℝ (fun _ : P=>k) q).mul hz
  have hγ := analytic_E_comp t3 (hK.sub hχ).neg
  have hβ := analytic_E_comp t2 hθ.neg
  have hα := analytic_E_comp t3 (hK.add hχ).neg
  have hG := hγ.mul (hβ.mul hα)
  have ht := analytic_E_comp (T0 κ) hZ.neg
  have hn : AnalyticAt ℝ (fun w : P=> (-1:ℝ) • R w) q :=
    (analyticAt_const : AnalyticAt ℝ (fun _ : P => (-1:ℝ)) q).smul hR
  have he := AnalyticAt.comp (f:=fun w : P=> (-1:ℝ) • R w)
    (NormedSpace.exp_analytic (𝕂:=ℝ) ((-1:ℝ) • R q)) hn
  have hp := (analytic_E_comp t3 hy).mul (analytic_E_comp Q hy.neg)
  exact (((hG.mul ht).mul he).mul hp)

theorem actual_registered_Maurer_Cartan {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {q : P} (κ k : ℝ) {y Zc zbar θ χ : P→ℝ} {R : P→M3}
    (hy : AnalyticAt ℝ y q) (hR : AnalyticAt ℝ R q)
    (hZ : AnalyticAt ℝ Zc q) (hz : AnalyticAt ℝ zbar q)
    (hθ : AnalyticAt ℝ θ q) (hχ : AnalyticAt ℝ χ q) (u v : P) :
    let U := fun w => movingRegisteredCompact κ k (y w) (R w) (Zc w) (zbar w) (θ w) (χ w)
    let C := fun w => movingCompactInv κ k (y w) (R w) (Zc w) (zbar w) (θ w) (χ w)
    mixedLogRate U C u v q-mixedLogRate U C v u q= -(bracket (lieRate U C u q) (lieRate U C v q)) := by
  dsimp only
  exact actual_analytic_Maurer_Cartan _ _ _ _ _
    (registered_compact_analytic κ k hy hR hZ hz hθ hχ)
    (registered_inverse_analytic κ k hy hR hZ hz hθ hχ)
    (Filter.Eventually.of_forall (fun w=>exact_moving_compact_inverse κ k _ _ _ _ _ _))

end SourceCompact


section TraceGram

private def traceWeight (κ : ℝ) : M3 →L[ℝ] ℝ :=
  (-κ) • (Complex.reCLM.comp (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap)

private theorem traceWeight_apply (κ : ℝ) (X : M3) : traceWeight κ X=-κ*X.trace.re := rfl

private theorem tracePairDerivative {F G : ℝ→M3} {u v : M3} {s : ℝ}
    (κ : ℝ) (hF : HasDerivAt F u s) (hG : HasDerivAt G v s) :
    HasDerivAt (fun t => pair κ (F t) (G t)) (pair κ u (G s)+pair κ (F s) v) s := by
  have h := (traceWeight κ).hasFDerivAt.comp_hasDerivAt s (hF.fun_mul hG)
  change HasDerivAt (fun t => traceWeight κ (F t*G t))
    (traceWeight κ (u*G s+F s*v)) s at h
  rw [map_add,traceWeight_apply,traceWeight_apply] at h
  simpa only [traceWeight_apply,pair] using h

private theorem compact_connection_pair_cancel (κ : ℝ) (J X Y : M3) :
    pair κ (bracket J X) Y + pair κ X (bracket J Y)=0 := by
  unfold pair bracket
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub]
  rw [← Matrix.mul_assoc X J Y,← Matrix.mul_assoc X Y J,Matrix.trace_mul_cycle X Y J]
  simp only [Complex.sub_re]
  ring

private theorem pair_sub_left (κ : ℝ) (X Y Z : M3) :
    pair κ (X-Y) Z=pair κ X Z-pair κ Y Z := by
  simp [pair,Matrix.sub_mul,Matrix.trace_sub,mul_sub]

private theorem pair_sub_right (κ : ℝ) (X Y Z : M3) :
    pair κ X (Y-Z)=pair κ X Y-pair κ X Z := by
  simp [pair,Matrix.trace_sub,mul_sub]

/-- Metric compatibility of the actual compact trace connection. In the
left-logarithmic frame raw derivatives differ by half the current commutator. -/
theorem actual_compact_metric_compatibility
    (κ : ℝ) {X Y : ℝ→M3} {X₁ Y₁ J : M3} {s : ℝ}
    (hX : HasDerivAt X (X₁-(1/2:ℝ) • bracket J (X s)) s)
    (hY : HasDerivAt Y (Y₁-(1/2:ℝ) • bracket J (Y s)) s) :
    HasDerivAt (fun t => pair κ (X t) (Y t)) (pair κ X₁ (Y s)+pair κ (X s) Y₁) s := by
  have h := tracePairDerivative κ hX hY
  rw [pair_sub_left,pair_sub_right,pair_smul_left,pair_smul_right] at h
  have hc := compact_connection_pair_cancel κ J (X s) (Y s)
  convert h using 1
  linarith only [hc]

/-- Second derivative of the compact Gram entry in the actual trace
connection, written in first and second covariant rates. -/
theorem actual_compact_Gram_second_jet
    (κ : ℝ) {X Y X₁ Y₁ J : ℝ→M3} {X₂ Y₂ : M3} {s : ℝ}
    (hX : ∀ᶠ t : ℝ in 𝓝 s, HasDerivAt X (X₁ t-(1/2:ℝ) • bracket (J t) (X t)) t)
    (hY : ∀ᶠ t : ℝ in 𝓝 s, HasDerivAt Y (Y₁ t-(1/2:ℝ) • bracket (J t) (Y t)) t)
    (hX₁ : HasDerivAt X₁ (X₂-(1/2:ℝ) • bracket (J s) (X₁ s)) s)
    (hY₁ : HasDerivAt Y₁ (Y₂-(1/2:ℝ) • bracket (J s) (Y₁ s)) s) :
    HasDerivAt (deriv (fun t => pair κ (X t) (Y t)))
      (pair κ X₂ (Y s)+2*pair κ (X₁ s) (Y₁ s)+pair κ (X s) Y₂) s := by
  have h1 := actual_compact_metric_compatibility κ hX₁ hY.self_of_nhds
  have h2 := actual_compact_metric_compatibility κ hX.self_of_nhds hY₁
  have he : (deriv (fun t => pair κ (X t) (Y t))) =ᶠ[𝓝 s]
      (fun t => pair κ (X₁ t) (Y t)+pair κ (X t) (Y₁ t)) := by
    filter_upwards [hX,hY] with t hx hy using (actual_compact_metric_compatibility κ hx hy).deriv
  have h := (h1.fun_add h2).congr_of_eventuallyEq he
  convert h using 1
  ring

end TraceGram

section Registration

theorem true_polar_area_rate {r φ : ℝ→ℝ} {r₁ φ₁ s : ℝ}
    (hr : HasDerivAt r r₁ s) (hφ : HasDerivAt φ φ₁ s) :
    let X := fun t => r t*Real.cos (φ t)
    let Y := fun t => r t*Real.sin (φ t)
    (X s*deriv Y s-Y s*deriv X s)/2=(r s)^2*φ₁/2 := by
  dsimp only
  rw [(hr.fun_mul hφ.sin).deriv,(hr.fun_mul hφ.cos).deriv]
  linear_combination ((r s)^2*φ₁/2)*Real.sin_sq_add_cos_sq (φ s)

/-- The literal registered mark in a polar jet, with angular phase rate,
registered optical height, and actual logarithmic angular length. -/
def polarRegisteredMark (B₀ : ℝ) (radius phaseY height normY : ℝ→ℝ) (s : ℝ) : ℝ :=
  (radius s)^2*phaseY s/2-B₀^2/2-height s*normY s

theorem literal_registered_mark_first_jet (B₀ : ℝ)
    {r p h l : ℝ→ℝ} {r₁ p₁ h₁ l₁ s : ℝ}
    (hr : HasDerivAt r r₁ s) (hp : HasDerivAt p p₁ s)
    (hh : HasDerivAt h h₁ s) (hl : HasDerivAt l l₁ s) :
    HasDerivAt (polarRegisteredMark B₀ r p h l)
      (r s*r₁*p s+(r s)^2*p₁/2-h₁*l s-h s*l₁) s := by
  have harea := (((hr.fun_pow 2).fun_mul hp).div_const 2).sub_const (B₀^2/2)
  have hd := harea.fun_sub (hh.fun_mul hl)
  change HasDerivAt (polarRegisteredMark B₀ r p h l) _ s at hd
  convert hd using 1
  simp only [show (2:ℕ)-1=1 by decide,Nat.cast_ofNat,pow_one]
  ring

/-- Second ordinary jet of the actual source area-height mark. This makes
the lower-first-jet remainder explicit. Conversion of derivatives of the
angular phase rate and length to the ambient acceleration covectors is
a separate geometric identity. -/
theorem literal_registered_mark_second_jet (B₀ : ℝ)
    {r p h l r₁ p₁ h₁ l₁ : ℝ→ℝ} {r₂ p₂ h₂ l₂ s : ℝ}
    (hr : ∀ᶠ t : ℝ in 𝓝 s, HasDerivAt r (r₁ t) t)
    (hp : ∀ᶠ t : ℝ in 𝓝 s, HasDerivAt p (p₁ t) t)
    (hh : ∀ᶠ t : ℝ in 𝓝 s, HasDerivAt h (h₁ t) t)
    (hl : ∀ᶠ t : ℝ in 𝓝 s, HasDerivAt l (l₁ t) t)
    (hr₁ : HasDerivAt r₁ r₂ s) (hp₁ : HasDerivAt p₁ p₂ s)
    (hh₁ : HasDerivAt h₁ h₂ s) (hl₁ : HasDerivAt l₁ l₂ s) :
    HasDerivAt (deriv (polarRegisteredMark B₀ r p h l))
      (r s*r₂*p s+(r s)^2*p₂/2-h₂*l s-h s*l₂+
       ((r₁ s)^2*p s+2*r s*r₁ s*p₁ s-2*h₁ s*l₁ s)) s := by
  have d₁ := (hr.self_of_nhds.fun_mul hr₁).fun_mul hp.self_of_nhds
  have d₂ := (((hr.self_of_nhds.fun_pow 2).fun_mul hp₁).div_const 2)
  have d₃ := hh₁.fun_mul hl.self_of_nhds
  have d₄ := hh.self_of_nhds.fun_mul hl₁
  have he : deriv (polarRegisteredMark B₀ r p h l) =ᶠ[𝓝 s]
      (fun t => r t*r₁ t*p t+(r t)^2*p₁ t/2-h₁ t*l t-h t*l₁ t) := by
    filter_upwards [hr,hp,hh,hl] with t ht hp' hh' hl'
    exact (literal_registered_mark_first_jet B₀ ht hp' hh' hl').deriv
  have hd := (((d₁.fun_add d₂).fun_sub d₃).fun_sub d₄).congr_of_eventuallyEq he
  convert hd using 1
  simp only [show (2 : ℕ)-1=1 by decide,Nat.cast_ofNat,pow_one]
  ring

end Registration

#print axioms actual_left_log_rate
#print axioms genuine_mixed_log_rate
#print axioms actual_analytic_Maurer_Cartan
#print axioms exact_moving_compact_inverse
#print axioms registered_inverse_analytic
#print axioms actual_registered_Maurer_Cartan
#print axioms actual_compact_torsion_free
#print axioms curvature_at_actual_compact_jet
#print axioms actual_compact_metric_compatibility
#print axioms actual_compact_Gram_second_jet
#print axioms true_polar_area_rate
#print axioms literal_registered_mark_first_jet
#print axioms literal_registered_mark_second_jet

end
end SAQG.Sections.Gravity.MaterialSecondJets

