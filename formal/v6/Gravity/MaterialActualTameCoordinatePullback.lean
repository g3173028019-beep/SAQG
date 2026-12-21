import Gravity.MaterialActualTameJointEstimate

/-! Actual finite-coordinate tensor pullback by a supplied smooth
coordinate map. Its input derivative loss is zero, with explicit
chain-rule factor. This is a local chart estimate and does not by
itself construct the auxiliary torus diffeomorphism. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open MaterialLinearExpression

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def actualMaterialCoordinateJacobian (Φ : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ)
    (q : H) (a i : Fin 4) : ℝ := e a (fderiv ℝ Φ q (d i))

def actualMaterialTensorPullback (Φ : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ)
    (h : H→MaterialSmallMatrix) (q : H) : MaterialSmallMatrix :=
  Matrix.of fun i j=>∑ a,∑ b,
    (actualMaterialCoordinateJacobian Φ d e q a i*actualMaterialCoordinateJacobian Φ d e q b j) *
      h (Φ q) a b

def actualMaterialPullbackExpression (Φ : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ)
    (i j : Fin 4) : MaterialMetricExpression H :=
  finSum 4 fun a=>finSum 4 fun b=>.scale
    (fun x=>actualMaterialCoordinateJacobian Φ d e x a i*actualMaterialCoordinateJacobian Φ d e x b j)
    (.slot (a,b))

theorem original_actual_material_pullback_order_zero
    (Φ : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ) (i j : Fin 4) :
    order (actualMaterialPullbackExpression Φ d e i j)≤0 :=
  order_finSum_le _ _ _ (fun _=>order_finSum_le _ _ _ (fun _=>le_rfl))

theorem original_actual_material_tensor_pullback_expression_exact
    (Φ : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ)
    (h : H→MaterialSmallMatrix) (q : H) (i j : Fin 4) :
    eval (fun a=>actualMetricJetSlots h a ∘ Φ) (actualMaterialPullbackExpression Φ d e i j) q =
      actualMaterialTensorPullback Φ d e h q i j := by
  simp only [actualMaterialPullbackExpression,eval_finSum,eval,actualMaterialTensorPullback,
    Matrix.of_apply,Function.comp_apply,actualMetricJetSlots]

theorem original_actual_material_pullback_coefficient_smooth
    (Φ : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ) (i j : Fin 4)
    {O : Set H} (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O) :
    SmoothCoefficients O (actualMaterialPullbackExpression Φ d e i j) := by
  have D (a i : Fin 4) : ContDiffOn ℝ ∞ (fun q=>actualMaterialCoordinateJacobian Φ d e q a i) O :=
    (e a).contDiff.comp_contDiffOn ((hΦ.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const)
  exact smoothCoefficients_finSum _ _ _ (fun a=>
    smoothCoefficients_finSum _ _ _ (fun b=>⟨(D a i).mul (D b j),True.intro⟩))

theorem original_actual_material_tensor_pullback_support
    (Φ : H→H) (hc : Continuous Φ) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ)
    (h : H→MaterialSmallMatrix) :
    tsupport (actualMaterialTensorPullback Φ d e h)⊆Φ ⁻¹' tsupport h := by
  apply closure_minimal _ ((isClosed_tsupport h).preimage hc)
  intro x hx
  by_contra hnot
  have g : h (Φ x)=0 := image_eq_zero_of_notMem_tsupport hnot
  apply hx
  ext i j
  simp [actualMaterialTensorPullback,g]

def materialAxialCompositionFactor (k : ℕ) (D : ℝ) : ℝ :=
  ∑ n∈Finset.range (k+1), (Nat.factorial n : ℝ)*D^n

theorem actual_material_open_composition_jet_bound
    {Φ : H→H} {f : H→ℝ} {O P : Set H} (hO : IsOpen O) (hP : IsOpen P)
    (sm : ContDiffOn ℝ ∞ Φ O) (sf : ContDiffOn ℝ ∞ f P) (mp : MapsTo Φ O P)
    {q : H} (hq : q∈O) (k : ℕ) (D B : ℝ)
    (hb : ∀ n,n≤k → ‖iteratedFDeriv ℝ n f (Φ q)‖≤B)
    (hd : ∀ n,1≤n → n≤k → ‖iteratedFDeriv ℝ n Φ q‖≤D^n) :
    ‖iteratedFDeriv ℝ k (f ∘ Φ) q‖≤(Nat.factorial k : ℝ)*B*D^k := by
  have e := norm_iteratedFDerivWithin_comp_le (𝕜:=ℝ) (n:=k) sf sm (by simp)
    hP.uniqueDiffOn hO.uniqueDiffOn mp hq (C:=B) (D:=D)
    (fun n hn=>by rw [iteratedFDerivWithin_of_isOpen n hP (mp hq)]; exact hb n hn)
    (fun n n0 hn=>by rw [iteratedFDerivWithin_of_isOpen n hO hq]; exact hd n n0 hn)
  rwa [iteratedFDerivWithin_of_isOpen k hO hq] at e

/-- The literal pullback by a prescribed smooth coordinate map costs
no derivatives of h. The factor depending on derivatives of the map
is explicit; it is in addition to the compact Jacobian-coefficient
Lebniz constant. -/
theorem original_actual_material_tensor_pullback_finite_Ck
    (Φ : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ) (i j : Fin 4)
    {O P K : Set H} (hO : IsOpen O) (hP : IsOpen P) (hK : IsCompact K)
    (sub : K⊆O) (mp : MapsTo Φ O P) (sm : ContDiffOn ℝ ∞ Φ O) (k : ℕ) :
    ∃ L≥0,∀ h : H→MaterialSmallMatrix,(∀ a b,ContDiffOn ℝ ∞ (fun x=>h x a b) P) →
      ∀ B D : ℝ,0≤B → 0≤D →
      (∀ q∈K,∀ a b n,n≤k → ‖iteratedFDeriv ℝ n (fun x=>h x a b) (Φ q)‖≤B) →
      (∀ q∈K,∀ n,1≤n → n≤k → ‖iteratedFDeriv ℝ n Φ q‖≤D^n) →
      ∀ q∈K,∀ n≤k,
        ‖iteratedFDeriv ℝ n (fun x=>actualMaterialTensorPullback Φ d e h x i j) q‖ ≤
          L*(materialAxialCompositionFactor k D*B) := by
  let A := actualMaterialPullbackExpression Φ d e i j
  have S : SmoothCoefficients O A := original_actual_material_pullback_coefficient_smooth Φ d e i j hO sm
  have ord : order A=0 := Nat.eq_zero_of_le_zero (original_actual_material_pullback_order_zero Φ d e i j)
  obtain ⟨L,L0,Q⟩ := finite_compact_Ck_bound A hO hK sub S k
  refine ⟨L,L0,?_⟩
  intro h hh B D B0 D0 hb hd q hq n hn
  let v := fun a : Fin 4×Fin 4=>actualMetricJetSlots h a ∘ Φ
  have smooth (a : Fin 4×Fin 4) : ContDiffOn ℝ ∞ (v a) O :=
    (hh a.1 a.2).comp sm mp
  have f0 : 0≤materialAxialCompositionFactor k D := Finset.sum_nonneg (fun n _=>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg D0 _))
  have vB (x : H) (hx : x∈K) (a : Fin 4×Fin 4) (r : ℕ) (hr : r≤k+order A) :
      ‖iteratedFDeriv ℝ r (v a) x‖≤materialAxialCompositionFactor k D*B := by
    rw [ord,add_zero] at hr
    have u := actual_material_open_composition_jet_bound hO hP sm (hh a.1 a.2) mp (sub hx) r D B
      (fun n hn=>hb x hx a.1 a.2 n (hn.trans hr))
      (fun n nn hn=>hd x hx n nn (hn.trans hr))
    apply u.trans
    have qle : (Nat.factorial r : ℝ)*D^r≤materialAxialCompositionFactor k D :=
      Finset.single_le_sum (f:=fun j=>(Nat.factorial j : ℝ)*D^j)
        (fun j _=>mul_nonneg (Nat.cast_nonneg _) (pow_nonneg D0 _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
    calc
      _ = ((Nat.factorial r : ℝ)*D^r)*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right qle B0
  have eq : eval v A=(fun x=>actualMaterialTensorPullback Φ d e h x i j) :=
    funext fun x=>original_actual_material_tensor_pullback_expression_exact Φ d e h x i j
  rw [←eq]
  exact Q v smooth (materialAxialCompositionFactor k D*B) (mul_nonneg f0 B0) vB q hq n hn

#print axioms original_actual_material_tensor_pullback_support
#print axioms original_actual_material_tensor_pullback_finite_Ck
end SAQG.Sections.Gravity.MaterialGramConnection
