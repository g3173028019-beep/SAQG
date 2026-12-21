import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! Finite connected-cover Poincaré assembly for the §27 weak screen.
All overlaps and variances here are true measure integrals. Local
reference constants may be unweighted chart means; only the final
global constant is the physical mean. This file neither supplies the
atlas's positive overlap graph nor proves a global weak/strong solution. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open MeasureTheory Set Filter
namespace SAQG.Full.Gravity.ProductScreen.CoverPoincare

variable {X : Type*} [MeasurableSpace X]

def varianceAbout (μ : Measure X) (U : Set X) (f : X→ℝ) (c : ℝ) : ℝ :=
  ∫ x in U,(f x-c)^2 ∂μ

def globalPhysicalMean (μ : Measure X) (f : X→ℝ) : ℝ :=
  (∫ x,f x ∂μ)/(μ.real univ)

private theorem shifted_square_integrable (μ : Measure X) [IsFiniteMeasure μ]
    (f : X→ℝ) (hf : Integrable f μ) (hf₂ : Integrable (fun x=>(f x)^2) μ) (c : ℝ) :
    Integrable (fun x=>(f x-c)^2) μ := by
  have E : (fun x=>(f x-c)^2)=(fun x=>(f x)^2-(2*c)*f x+c^2) := by funext x; ring
  rw [E]
  exact (hf₂.sub (hf.const_mul (2*c))).add (integrable_const _)

theorem varianceAbout_nonnegative (μ : Measure X) (U : Set X) (f : X→ℝ) (c : ℝ) :
    0≤varianceAbout μ U f c := integral_nonneg (fun _=>sq_nonneg _)

theorem actual_global_physical_mean_minimizes_square
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : 0<μ.real univ)
    (f : X→ℝ) (hf : Integrable f μ) (hf₂ : Integrable (fun x=>(f x)^2) μ) (c : ℝ) :
    varianceAbout μ univ f c =
      varianceAbout μ univ f (globalPhysicalMean μ f)+
        μ.real univ*(c-globalPhysicalMean μ f)^2 := by
  let m := globalPhysicalMean μ f
  have shiftInt : Integrable (fun x=>f x-m) μ := hf.sub (integrable_const _)
  have hzero : (∫ x,f x-m ∂μ)=0 := by
    rw [integral_sub hf (integrable_const _),integral_const,smul_eq_mul]
    unfold m globalPhysicalMean
    field_simp [hμ.ne']
    ring
  have E (x : X) : (f x-c)^2=(f x-m)^2+2*(m-c)*(f x-m)+(c-m)^2 := by ring
  change varianceAbout μ univ f c=varianceAbout μ univ f m+μ.real univ*(c-m)^2
  unfold varianceAbout
  simp only [Measure.restrict_univ]
  simp_rw [E]
  have A := shifted_square_integrable μ f hf hf₂ m
  have B := shiftInt.const_mul (2*(m-c))
  have C : Integrable (fun _ : X=>(c-m)^2) μ := integrable_const _
  have first := integral_add (A.add B) C
  simp only [Pi.add_apply] at first
  rw [first,integral_add A B,integral_const_mul,hzero,
    mul_zero,add_zero,integral_const,smul_eq_mul]

/-- On each measured positive overlap, the discrepancy of arbitrary
reference constants is controlled by the two actual patch variances. -/
theorem actual_positive_overlap_centres
    (μ : Measure X) [IsFiniteMeasure μ]
    (f : X→ℝ) (hf : Integrable f μ) (hf₂ : Integrable (fun x=>(f x)^2) μ)
    (U V : Set X) (a b δ : ℝ) (hd : 0<δ) (hUV : δ≤μ.real (U∩V)) :
    (a-b)^2 ≤ 2*(varianceAbout μ U f a+varianceAbout μ V f b)/δ := by
  let T := U∩V
  have AI : Integrable (fun x=>(f x-a)^2) μ := shifted_square_integrable μ f hf hf₂ a
  have BI : Integrable (fun x=>(f x-b)^2) μ := shifted_square_integrable μ f hf hf₂ b
  have AT : (∫ x in T,(f x-a)^2 ∂μ)≤varianceAbout μ U f a :=
    setIntegral_mono_set AI.integrableOn (ae_of_all _ fun _=>sq_nonneg _)
      (inter_subset_left : T⊆U).eventuallySubset
  have BT : (∫ x in T,(f x-b)^2 ∂μ)≤varianceAbout μ V f b :=
    setIntegral_mono_set BI.integrableOn (ae_of_all _ fun _=>sq_nonneg _)
      (inter_subset_right : T⊆V).eventuallySubset
  have I : (∫ _x in T,(a-b)^2 ∂μ)≤∫ x in T,2*((f x-a)^2+(f x-b)^2) ∂μ := by
    apply integral_mono (integrable_const ((a-b)^2))
      (((AI.add BI).const_mul (2:ℝ)).integrableOn)
    intro x
    change (a-b)^2 ≤ 2*((f x-a)^2+(f x-b)^2)
    nlinarith only [sq_nonneg ((f x-a)+(f x-b))]
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,
    integral_add AI.integrableOn BI.integrableOn] at I
  apply (le_div_iff₀ hd).2
  calc
    _ = δ*(a-b)^2 := mul_comm _ _
    _ ≤ μ.real T*(a-b)^2 := mul_le_mul_of_nonneg_right hUV (sq_nonneg _)
    _ ≤ 2*((∫ x in T,(f x-a)^2 ∂μ)+(∫ x in T,(f x-b)^2 ∂μ)) := I
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add AT BT) (by norm_num)

private theorem actual_patch_anchor_bound
    (μ : Measure X) [IsFiniteMeasure μ] (f : X→ℝ)
    (hf : Integrable f μ) (hf₂ : Integrable (fun x=>(f x)^2) μ)
    (U : Set X) (c a : ℝ) :
    varianceAbout μ U f a ≤
      2*varianceAbout μ U f c+2*μ.real U*(c-a)^2 := by
  have H : varianceAbout μ U f a≤∫ x in U,2*((f x-c)^2+(c-a)^2) ∂μ := by
    apply integral_mono (shifted_square_integrable μ f hf hf₂ a).integrableOn
      ((((shifted_square_integrable μ f hf hf₂ c).add (integrable_const _)).const_mul
        (2:ℝ)).integrableOn)
    intro x
    change (f x-a)^2 ≤ 2*((f x-c)^2+(c-a)^2)
    nlinarith only [sq_nonneg ((f x-c)-(c-a))]
  rw [integral_const_mul,integral_add (shifted_square_integrable μ f hf hf₂ c).integrableOn
    (integrable_const _),setIntegral_const,smul_eq_mul] at H
  unfold varianceAbout at H ⊢
  linarith only [H]

private theorem sum_cover_anchors {ι : Type*} [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X→ℝ)
    (hf : Integrable f μ) (hf₂ : Integrable (fun x=>(f x)^2) μ)
    (U : ι→Set X) (hU : ∀ i,MeasurableSet (U i))
    (cover : ∀ᵐ x ∂μ,∃ i,x∈U i) (a : ℝ) :
    varianceAbout μ univ f a ≤ ∑ i,varianceAbout μ (U i) f a := by
  classical
  let g := fun x=>(f x-a)^2
  let fn := fun (i : ι)=> (U i).indicator g
  have hfn (i : ι) : Integrable (fn i) μ :=
    (shifted_square_integrable μ f hf hf₂ a).indicator (hU i)
  have H : (∫ x,g x ∂μ)≤∫ x,∑ i,fn i x ∂μ := by
    apply integral_mono_ae (shifted_square_integrable μ f hf hf₂ a)
      (integrable_finsetSum (s:=Finset.univ) (fun i _=>hfn i))
    filter_upwards [cover] with x hx
    obtain ⟨i,hi⟩ := hx
    calc
      g x=fn i x := (indicator_of_mem hi g).symm
      _≤_ := by
        apply Finset.single_le_sum (f:=fun j : ι=>fn j x) (s:=Finset.univ) _ (Finset.mem_univ i)
        intro j _
        unfold fn
        by_cases H : x∈U j
        · rw [indicator_of_mem H]; exact sq_nonneg _
        · rw [indicator_of_notMem H]
  rw [integral_finsetSum _ (fun i _=>hfn i)] at H
  simp only [fn,integral_indicator (hU _)] at H
  simpa only [g,varianceAbout,Measure.restrict_univ] using H

private theorem square_centres_along_path {ι : Type*} [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X→ℝ)
    (hf : Integrable f μ) (hf₂ : Integrable (fun x=>(f x)^2) μ)
    (U : ι→Set X) (c : ι→ℝ) (δ : ℝ) (hd : 0<δ)
    (anchor i : ι) (n N : ℕ) (L : n≤N) (p : ℕ→ι) (p₀ : p 0=anchor) (pn : p n=i)
    (edges : ∀ k<n,δ≤μ.real (U (p (k+1))∩U (p k))) :
    (c i-c anchor)^2 ≤ (4*(N:ℝ)^2/δ)*(∑ j,varianceAbout μ (U j) f (c j)) := by
  classical
  let V := fun j=>varianceAbout μ (U j) f (c j)
  let total := ∑ j,V j
  let d := fun k=>c (p (k+1))-c (p k)
  have nonV (j : ι) : 0≤V j := varianceAbout_nonnegative _ _ _ _
  have each (j : ι) : V j≤total := Finset.single_le_sum (fun j _=>nonV j) (Finset.mem_univ j)
  have hTot : 0≤total := Finset.sum_nonneg (fun j _=>nonV j)
  have hEdge (k : ℕ) (K : k∈Finset.range n) : (d k)^2≤4/δ*total := by
    have H := actual_positive_overlap_centres μ f hf hf₂ (U (p (k+1))) (U (p k))
      (c (p (k+1))) (c (p k)) δ hd (edges k (Finset.mem_range.1 K))
    change (d k)^2≤2*(V (p (k+1))+V (p k))/δ at H
    calc
      _≤_ := H
      _≤2*(total+total)/δ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (each _) (each _)) (by norm_num)) hd.le
      _=_ := by ring
  have Tel (k : ℕ) : (∑ l∈Finset.range k,d l)=c (p k)-c (p 0) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; unfold d; ring
  have T := Tel n
  rw [p₀,pn] at T
  have CS := sq_sum_le_card_mul_sum_sq (s:=Finset.range n) (f:=d)
  rw [T,Finset.card_range] at CS
  have cast : (n:ℝ)≤(N:ℝ) := by exact_mod_cast L
  change (c i-c anchor)^2 ≤ (4*(N:ℝ)^2/δ)*total
  calc
    _ ≤ (n:ℝ)*(∑ k∈Finset.range n,(d k)^2) := CS
    _ ≤ (n:ℝ)*(∑ _k∈Finset.range n,(4/δ)*total) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hEdge) (Nat.cast_nonneg _)
    _ = (4*(n:ℝ)^2/δ)*total := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) cast 2) (by norm_num)) hd.le) hTot

/-- Finite connected-cover gluing with explicit conservative constant.
`N` bounds the path lengths to an anchor and `δ` is a uniform
positive lower overlap measure. Paths need not be simple. The total
counted area is allowed to exceed the area of the screen. -/
theorem actual_finite_connected_cover_variance {ι : Type*} [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : 0<μ.real univ)
    (f : X→ℝ) (hf : Integrable f μ) (hf₂ : Integrable (fun x=>(f x)^2) μ)
    (U : ι→Set X) (hU : ∀ i,MeasurableSet (U i)) (cover : ∀ᵐ x ∂μ,∃ i,x∈U i)
    (c : ι→ℝ) (anchor : ι) (N : ℕ) (δ : ℝ) (hd : 0<δ)
    (paths : ∀ i,∃ n≤N,∃ p : ℕ→ι,p 0=anchor ∧ p n=i ∧
      ∀ k<n,δ≤μ.real (U (p (k+1))∩U (p k))) :
    varianceAbout μ univ f (globalPhysicalMean μ f) ≤
      (2+8*(N:ℝ)^2*(∑ i,μ.real (U i))/δ)*(∑ i,varianceAbout μ (U i) f (c i)) := by
  classical
  let total := ∑ i,varianceAbout μ (U i) f (c i)
  let K := (4*(N:ℝ)^2/δ)*total
  have diff (i : ι) : (c i-c anchor)^2≤K := by
    obtain ⟨n,L,p,H,T,E⟩ := paths i
    exact square_centres_along_path μ f hf hf₂ U c δ hd anchor i n N L p H T E
  have A := actual_global_physical_mean_minimizes_square μ hμ f hf hf₂ (c anchor)
  have M : varianceAbout μ univ f (globalPhysicalMean μ f)≤varianceAbout μ univ f (c anchor) := by
    have H : 0≤μ.real univ*(c anchor-globalPhysicalMean μ f)^2 := by positivity
    linarith only [A,H]
  calc
    _ ≤ _ := M
    _ ≤ ∑ i,varianceAbout μ (U i) f (c anchor) :=
      sum_cover_anchors μ f hf hf₂ U hU cover (c anchor)
    _ ≤ ∑ i,(2*varianceAbout μ (U i) f (c i)+2*μ.real (U i)*K) := by
      apply Finset.sum_le_sum
      intro i _
      have m0 : 0≤2*μ.real (U i) := by positivity
      exact (actual_patch_anchor_bound μ f hf hf₂ (U i) (c i) (c anchor)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (diff i) m0))
    _ = _ := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      have B : (∑ i,2*μ.real (U i)*K)=2*(∑ i,μ.real (U i))*K := by
        rw [←Finset.sum_mul,←Finset.mul_sum]
      rw [B]
      change 2*total+2*(∑ i,μ.real (U i))*K=_
      unfold K
      ring

/-- Quantitative Poincaré gluing consumes independently verified local
energy controls, without identifying their reference constants with
the physical area means of the individual patches. -/
theorem actual_finite_connected_cover_poincare {ι : Type*} [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : 0<μ.real univ)
    (f : X→ℝ) (hf : Integrable f μ) (hf₂ : Integrable (fun x=>(f x)^2) μ)
    (U : ι→Set X) (hU : ∀ i,MeasurableSet (U i)) (cover : ∀ᵐ x ∂μ,∃ i,x∈U i)
    (c : ι→ℝ) (anchor : ι) (N : ℕ) (δ : ℝ) (hd : 0<δ)
    (paths : ∀ i,∃ n≤N,∃ p : ℕ→ι,p 0=anchor ∧ p n=i ∧
      ∀ k<n,δ≤μ.real (U (p (k+1))∩U (p k)))
    (localEnergy localConstant : ι→ℝ)
    (localBound : ∀ i,varianceAbout μ (U i) f (c i)≤localConstant i*localEnergy i) :
    varianceAbout μ univ f (globalPhysicalMean μ f) ≤
      (2+8*(N:ℝ)^2*(∑ i,μ.real (U i))/δ)*(∑ i,localConstant i*localEnergy i) := by
  refine (actual_finite_connected_cover_variance μ hμ f hf hf₂ U hU cover c anchor N δ hd paths).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>localBound i)) (by positivity)

#print axioms actual_global_physical_mean_minimizes_square
#print axioms actual_positive_overlap_centres
#print axioms actual_finite_connected_cover_variance
#print axioms actual_finite_connected_cover_poincare
end SAQG.Full.Gravity.ProductScreen.CoverPoincare
end
