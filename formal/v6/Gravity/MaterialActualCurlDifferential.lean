import Gravity.MaterialFullPullbackVariation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! §9, lift:curl and lift:inverse, ll.2427–2458. These are actual
Fréchet derivatives, with compact-support transport on a regular patch.
The nonvanishing curl is geometric input; it is not deduced for an
arbitrary material field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Filter Set
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def materialDensityDerivative (e : H) (om a : H→ℝ) (q : H) : ℝ :=
  scalarPartial a e q+om q*a q

def materialActualCurl (e b : H) (ωe ωb : H→ℝ) (q : H) : ℝ :=
  scalarPartial ωb e q-scalarPartial ωe b q

private theorem smooth_partial (e : H) {f : H→ℝ} {q : H} (h : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (scalarPartial f e) q := by
  let E : (H→L[ℝ] ℝ)→L[ℝ] ℝ := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) e
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ f) q := h.fderiv_right (by simp)
  exact E.contDiff.contDiffAt.comp q hD

private theorem partial_add_apply {f g : H→ℝ} {q : H}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (e : H) :
    scalarPartial (fun x=>f x+g x) e q=scalarPartial f e q+scalarPartial g e q := by
  unfold scalarPartial
  rw [(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]
  rfl

private theorem partial_mul_apply {f g : H→ℝ} {q : H}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (e : H) :
    scalarPartial (fun x=>f x*g x) e q=
      scalarPartial f e q*g q+f q*scalarPartial g e q := by
  unfold scalarPartial
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  change f q*(fderiv ℝ g q) e+g q*(fderiv ℝ f q) e=_
  ring

private theorem partials_commute (a b : H) {f : H→ℝ} {q : H}
    (hf : ContDiffAt ℝ ∞ f q) :
    scalarPartial (scalarPartial f b) a q=scalarPartial (scalarPartial f a) b q := by
  have hs : ContDiffAt ℝ 2 f q := hf.of_le (by simp)
  let E (u : H) : (H→L[ℝ] ℝ)→L[ℝ] ℝ :=
    ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) u
  have hd := (hs.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have S (u v : H) : scalarPartial (scalarPartial f u) v q=
      fderiv ℝ (fderiv ℝ f) q v u := by
    change fderiv ℝ (E u ∘ fderiv ℝ f) q v=_
    rw [((E u).hasFDerivAt.comp q hd.hasFDerivAt).fderiv]
    rfl
  rw [S,S]
  exact hs.isSymmSndFDerivAt (by simp) a b

/-- The physical density commutator equals the curl using genuine mixed
Fréchet second derivatives, not a postulated derivation algebra. -/
theorem original_actual_material_density_commutator
    (e b : H) (ωe ωb a : H→ℝ) (q : H)
    (he : ContDiffAt ℝ ∞ ωe q) (hb : ContDiffAt ℝ ∞ ωb q)
    (ha : ContDiffAt ℝ ∞ a q) :
    materialDensityDerivative e ωe (materialDensityDerivative b ωb a) q -
      materialDensityDerivative b ωb (materialDensityDerivative e ωe a) q =
      materialActualCurl e b ωe ωb q*a q := by
  have dn {f : H→ℝ} (h : ContDiffAt ℝ ∞ f q) : DifferentiableAt ℝ f q :=
    h.differentiableAt (by simp)
  unfold materialDensityDerivative materialActualCurl
  rw [partial_add_apply (g:=fun x=>ωb x*a x) (dn (smooth_partial b ha)) ((dn hb).mul (dn ha)),
      partial_add_apply (g:=fun x=>ωe x*a x) (dn (smooth_partial e ha)) ((dn he).mul (dn ha)),
      partial_mul_apply (f:=ωb) (g:=a) (dn hb) (dn ha),partial_mul_apply (f:=ωe) (g:=a) (dn he) (dn ha),
      partials_commute e b ha]
  ring

def materialCurlSquare (t : H) (d : Fin 3→H) (ωt : H→ℝ) (om : Fin 3→H→ℝ) (q : H) : ℝ :=
  ∑ i, (materialActualCurl t (d i) ωt (om i) q)^2

def materialCurlPotential (t : H) (d : Fin 3→H) (ωt : H→ℝ) (om : Fin 3→H→ℝ)
    (f : H→ℝ) (i : Fin 3) (q : H) : ℝ :=
  f q*materialActualCurl t (d i) ωt (om i) q/materialCurlSquare t d ωt om q

def materialCurlTemporalCurrent (t : H) (d : Fin 3→H) (ωt : H→ℝ) (om : Fin 3→H→ℝ)
    (f : H→ℝ) (q : H) : ℝ :=
  ∑ i, materialDensityDerivative (d i) (om i) (materialCurlPotential t d ωt om f i) q

def materialCurlSpatialCurrent (t : H) (d : Fin 3→H) (ωt : H→ℝ) (om : Fin 3→H→ℝ)
    (f : H→ℝ) (i : Fin 3) (q : H) : ℝ :=
  -materialDensityDerivative t ωt (materialCurlPotential t d ωt om f i) q

private theorem smooth_curl (t b : H) {ωt ωb : H→ℝ} {q : H}
    (hT : ContDiffAt ℝ ∞ ωt q) (hB : ContDiffAt ℝ ∞ ωb q) :
    ContDiffAt ℝ ∞ (materialActualCurl t b ωt ωb) q :=
  (smooth_partial t hB).sub (smooth_partial b hT)

private theorem smooth_curl_potential (t : H) (d : Fin 3→H) {ωt : H→ℝ}
    {om : Fin 3→H→ℝ} {f : H→ℝ} {q : H}
    (hT : ContDiffAt ℝ ∞ ωt q) (hI : ∀ i,ContDiffAt ℝ ∞ (om i) q)
    (hF : ContDiffAt ℝ ∞ f q) (hne : materialCurlSquare t d ωt om q≠0) (i : Fin 3) :
    ContDiffAt ℝ ∞ (materialCurlPotential t d ωt om f i) q := by
  have hS : ContDiffAt ℝ ∞ (materialCurlSquare t d ωt om) q := by
    unfold materialCurlSquare
    exact ContDiffAt.sum (s:=Finset.univ) (fun j _=>(smooth_curl t (d j) hT (hI j)).pow 2)
  exact (hF.mul (smooth_curl t (d i) hT (hI i))).div hS hne

private theorem smooth_density_derivative (d : H) {om f : H→ℝ} {q : H}
    (hw : ContDiffAt ℝ ∞ om q) (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (materialDensityDerivative d om f) q :=
  (smooth_partial d hf).add (hw.mul hf)

private theorem density_finset_sum {ι : Type*} (s : Finset ι) (e : H)
    (om : H→ℝ) (a : ι→H→ℝ) (q : H) (h : ∀ j∈s,DifferentiableAt ℝ (a j) q) :
    materialDensityDerivative e om (fun x=>∑ j∈s,a j x) q =
      ∑ j∈s, materialDensityDerivative e om (a j) q := by
  have hd := HasFDerivAt.fun_sum (u:=s) (fun j hj=>(h j hj).hasFDerivAt)
  unfold materialDensityDerivative scalarPartial
  rw [hd.fderiv,Finset.mul_sum,Finset.sum_add_distrib]
  let ev : (H→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) e
  exact congrArg (fun u : ℝ=>u+∑ i∈s,om q*a i q) (map_sum ev (fun i=>fderiv ℝ (a i) q) s)

private theorem density_neg (e : H) (om : H→ℝ) (a : H→ℝ) (q : H)
    (h : DifferentiableAt ℝ a q) :
    materialDensityDerivative e om (fun x=>-a x) q=-materialDensityDerivative e om a q := by
  unfold materialDensityDerivative scalarPartial
  rw [h.hasFDerivAt.fun_neg.fderiv]
  simp [add_comm]

/-- Exact original divergence of W, displaying the prescribed half-trace
f. The actual physical C⁻¹ and nine normal rows are independent stages. -/
theorem original_actual_curl_inverse_divergence
    (t : H) (d : Fin 3→H) (ωt : H→ℝ) (om : Fin 3→H→ℝ)
    (f : H→ℝ) (q : H) (hT : ContDiffAt ℝ ∞ ωt q)
    (hI : ∀ i,ContDiffAt ℝ ∞ (om i) q) (hF : ContDiffAt ℝ ∞ f q)
    (hne : materialCurlSquare t d ωt om q≠0) :
    materialDensityDerivative t ωt (materialCurlTemporalCurrent t d ωt om f) q +
      ∑ i, materialDensityDerivative (d i) (om i) (materialCurlSpatialCurrent t d ωt om f i) q =
      f q := by
  let L := materialCurlPotential t d ωt om f
  have hL (i : Fin 3) := smooth_curl_potential t d hT hI hF hne i
  have A (i : Fin 3) := (smooth_density_derivative (d i) (hI i) (hL i)).differentiableAt (by simp)
  have B (i : Fin 3) := (smooth_density_derivative t hT (hL i)).differentiableAt (by simp)
  unfold materialCurlTemporalCurrent materialCurlSpatialCurrent
  rw [density_finset_sum _ _ _ _ _ (fun j _=>A j)]
  simp_rw [density_neg _ _ _ _ (B _)]
  rw [←Finset.sum_add_distrib]
  simp_rw [←sub_eq_add_neg,original_actual_material_density_commutator t _ ωt _ _ q hT (hI _) (hL _)]
  unfold materialCurlPotential
  have H (i : Fin 3) :
      materialActualCurl t (d i) ωt (om i) q *
        (f q*materialActualCurl t (d i) ωt (om i) q/materialCurlSquare t d ωt om q) =
      (f q/materialCurlSquare t d ωt om q)*(materialActualCurl t (d i) ωt (om i) q)^2 := by ring
  simp_rw [H,←Finset.mul_sum]
  change f q / materialCurlSquare t d ωt om q * materialCurlSquare t d ωt om q = f q
  exact div_mul_cancel₀ _ hne

/-- Outside the closed support of f, the registered field and its first
derivatives vanish; the formula does not require dividing by a nonzero
curl outside that support. -/
theorem original_actual_curl_inverse_support
    (t : H) (d : Fin 3→H) (ωt : H→ℝ) (om : Fin 3→H→ℝ) (f : H→ℝ) :
    tsupport (materialCurlTemporalCurrent t d ωt om f) ⊆ tsupport f ∧
      ∀ i, tsupport (materialCurlSpatialCurrent t d ωt om f i) ⊆ tsupport f := by
  have Lsupp (i : Fin 3) : tsupport (materialCurlPotential t d ωt om f i) ⊆ tsupport f := by
    let G := fun q=>materialActualCurl t (d i) ωt (om i) q / materialCurlSquare t d ωt om q
    have EQ : materialCurlPotential t d ωt om f i = f*G := by
      funext q
      dsimp [materialCurlPotential,G]
      ring
    rw [EQ]
    exact tsupport_mul_subset_left
  have Z (i : Fin 3) (u : H) (Ω : H→ℝ) (q : H) (hq : q∉tsupport f) :
      materialDensityDerivative u Ω (materialCurlPotential t d ωt om f i) q=0 := by
    have hqi : q∉tsupport (materialCurlPotential t d ωt om f i) := fun h=>hq (Lsupp i h)
    unfold materialDensityDerivative scalarPartial
    rw [fderiv_of_notMem_tsupport ℝ hqi, image_eq_zero_of_notMem_tsupport hqi]
    simp
  constructor
  · apply closure_minimal _ (isClosed_tsupport f)
    intro q hq
    by_contra hn
    apply hq
    unfold materialCurlTemporalCurrent
    simp_rw [Z _ _ _ _ hn,Finset.sum_const_zero]
  · intro i
    apply closure_minimal _ (isClosed_tsupport f)
    intro q hq
    by_contra hn
    apply hq
    unfold materialCurlSpatialCurrent
    rw [Z _ _ _ _ hn,neg_zero]

#print axioms original_actual_material_density_commutator
#print axioms original_actual_curl_inverse_divergence
#print axioms original_actual_curl_inverse_support
end SAQG.Sections.Gravity.MaterialGramConnection
