import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Quantitative signed squared-edge energy near a constant metric on a chart.
A genuine geodesic's existence, affine parametrization and Christoffel bounds
are independent inputs. This file establishes the endpoint cancellation and
a quantitative difference between the signed geodesic energy and straight
linearized metric sampling, not an identity of those two energies. -/
namespace SAQG.Sections.Gravity
open Set MeasureTheory
open scoped Interval
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev EdgeMetric (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

def SymEdge (G : EdgeMetric E) : Prop := ∀ x y, G x y = G y x

/-- The signed action is the usual energy integral on an affine unit parameter
interval. For an actual affinely parametrized geodesic with constant metric
speed, it is the signed squared length calibrated in this chart. -/
def edgeEnergy (G : E → EdgeMetric E) (γ vel : ℝ → E) : ℝ :=
  ∫ t in (0:ℝ)..1, G (γ t) (vel t) (vel t)

def straight (start e : E) (t : ℝ) : E := start + t • e

theorem straight_deriv (start e : E) (t : ℝ) :
    HasDerivAt (straight start e) e t := by
  convert (hasDerivAt_const t start).add ((hasDerivAt_id t).smul_const e) using 1
  · rfl
  · simp

/-- The affine endpoint first variation of the constant metric energy. This
holds for indefinite G, with no spurious minimization hypothesis. -/
theorem affine_endpoint_cancellation (G : EdgeMetric E) (e : E)
    (δ δ' : ℝ → E) (dδ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt δ (δ' t) t)
    (vcon : Continuous δ') (endpoint : δ 0=δ 1) :
    (∫ t in (0:ℝ)..1, G e (δ' t))=0 := by
  have hi : IntervalIntegrable (fun t => G e (δ' t)) volume 0 1 :=
    ((G e).continuous.comp vcon).intervalIntegrable _ _
  have hder (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      HasDerivAt (fun q => G e (δ q)) (G e (δ' t)) t :=
    (G e).hasFDerivAt.comp_hasDerivAt t (dδ t (by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi,endpoint,sub_self]

/-- The same endpoint formula also proves exact interpolation of the constant
metric by independent affine legs. It determines the first variation of
signed squared length from the metric integral when endpoint energy terms
vanish; quantitative comparison is below. -/
theorem affine_linearized_sample (G : EdgeMetric E) (e : E) (h : ℝ → EdgeMetric E)
    (δ δ' : ℝ → E) (dδ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt δ (δ' t) t)
    (vcon : Continuous δ') (hcon : Continuous h) (endpoint : δ 0=δ 1) :
    (∫ t in (0:ℝ)..1, h t e e+2*G e (δ' t)) = ∫ t in (0:ℝ)..1, h t e e := by
  have hhi : IntervalIntegrable (fun t => h t e e) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hGi : IntervalIntegrable (fun t => 2*G e (δ' t)) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_add hhi hGi,intervalIntegral.integral_const_mul,
    affine_endpoint_cancellation G e δ δ' dδ vcon endpoint,mul_zero,add_zero]

private theorem bilinear_bound (G : EdgeMetric E) (x y : E) :
    |G x y|≤‖G‖*‖x‖*‖y‖ := by
  rw [←Real.norm_eq_abs]
  exact ((G x).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (G.le_opNorm x) (norm_nonneg y))

/-- Endpoint-preserving deviation of an affine physical geodesic in the chosen
chart from its straight segment over a unit parameter interval. The O(a²κ)
velocity/position bound follows geometrically from the short-geodesic boundary
value problem; it is recorded, rather than put equal to the output estimate. -/
structure GeodesicEdge (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  start : E
  e : E
  base : EdgeMetric E
  pert : E → EdgeMetric E
  δ : ℝ → E
  dδ : ℝ → E
  hbase : SymEdge base
  hpert : ∀ x, SymEdge (pert x)
  cpert : Continuous pert
  cδ : Continuous δ
  cv : Continuous dδ
  deriv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt δ (dδ t) t
  ends : δ 0=0 ∧ δ 1=0

def GeodesicEdge.curve (D : GeodesicEdge E) (t : ℝ) := straight D.start D.e t+D.δ t
def GeodesicEdge.velocity (D : GeodesicEdge E) (t : ℝ) := D.e+D.dδ t

theorem GeodesicEdge.actual_deriv (D : GeodesicEdge E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt D.curve (D.velocity t) t := (straight_deriv _ _ _).add (D.deriv t ht)

def GeodesicEdge.terms (D : GeodesicEdge E) (t : ℝ) : ℝ :=
   D.base (D.dδ t) (D.dδ t) +
    (D.pert (D.curve t) - D.pert (straight D.start D.e t)) D.e D.e +
    2*(D.pert (D.curve t) D.e (D.dδ t)) + D.pert (D.curve t) (D.dδ t) (D.dδ t)

private theorem edge_add_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : E →L[ℝ] V) (x : E) : (f+g) x=f x+g x := rfl

private theorem edge_sub_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : E →L[ℝ] V) (x : E) : (f-g) x=f x-g x := rfl

theorem GeodesicEdge.point_expansion (D : GeodesicEdge E) (t : ℝ) :
    (D.base + D.pert (D.curve t)) (D.velocity t) (D.velocity t) =
      (D.base + D.pert (straight D.start D.e t)) D.e D.e +
      2*D.base D.e (D.dδ t)+D.terms t := by
  unfold GeodesicEdge.velocity GeodesicEdge.terms
  simp only [edge_add_apply,edge_sub_apply,map_add]
  rw [D.hbase (D.dδ t) D.e,D.hpert _ (D.dδ t) D.e]
  ring

theorem GeodesicEdge.energy_remainder (D : GeodesicEdge E) :
    edgeEnergy (fun x => D.base+D.pert x) D.curve D.velocity -
    edgeEnergy (fun x => D.base+D.pert x) (straight D.start D.e) (fun _ => D.e) =
      ∫ t in (0:ℝ)..1, D.terms t := by
  have C : Continuous D.curve := by
    unfold GeodesicEdge.curve straight
    exact (continuous_const.add (continuous_id.smul continuous_const)).add D.cδ
  have he : Continuous (fun _ : ℝ => D.e) := continuous_const
  have hv : Continuous D.dδ := D.cv
  have cbase : Continuous (fun _ : ℝ => D.base) := continuous_const
  have straightC : Continuous (straight D.start D.e) := by
    unfold straight
    exact continuous_const.add (continuous_id.smul continuous_const)
  have P : Continuous (fun t => D.pert (D.curve t)) := D.cpert.comp C
  have Q : Continuous (fun t => D.pert (straight D.start D.e t)) := D.cpert.comp straightC
  let g0 := fun t => (D.base+D.pert (straight D.start D.e t)) D.e D.e
  let g1 := fun t => 2*D.base D.e (D.dδ t)
  have h0 : Continuous g0 := by
    unfold g0
    simp only [edge_add_apply]
    exact ((cbase.clm_apply he).clm_apply he).add ((Q.clm_apply he).clm_apply he)
  have h1 : Continuous g1 := continuous_const.mul ((cbase.clm_apply he).clm_apply hv)
  have h2 : Continuous D.terms := by
    unfold GeodesicEdge.terms
    simp only [edge_sub_apply]
    exact (((cbase.clm_apply hv).clm_apply hv).add
      (((P.clm_apply he).clm_apply he).sub ((Q.clm_apply he).clm_apply he))).add
      (continuous_const.mul ((P.clm_apply he).clm_apply hv)) |>.add ((P.clm_apply hv).clm_apply hv)
  have e0 : (∫ t in (0:ℝ)..1, g1 t)=0 := by
    unfold g1
    rw [intervalIntegral.integral_const_mul,affine_endpoint_cancellation D.base D.e D.δ D.dδ
      D.deriv D.cv (D.ends.1.trans D.ends.2.symm),mul_zero]
  unfold edgeEnergy
  have step1 : (∫ t in (0:ℝ)..1, (D.base+D.pert (D.curve t)) (D.velocity t) (D.velocity t)) =
      ∫ t in (0:ℝ)..1, (g0 t + g1 t) + D.terms t :=
    intervalIntegral.integral_congr (fun t _ => D.point_expansion t)
  have step2 : (∫ t in (0:ℝ)..1, (g0 t+g1 t)+D.terms t)=
      (∫ t in (0:ℝ)..1, g0 t)+(∫ t in (0:ℝ)..1, D.terms t) := by
    calc
      _ = (∫ t in (0:ℝ)..1, g0 t+g1 t)+(∫ t in (0:ℝ)..1, D.terms t) :=
        intervalIntegral.integral_add ((h0.add h1).intervalIntegrable _ _) (h2.intervalIntegrable _ _)
      _ = _ := by
        have h : (∫ t in (0:ℝ)..1, g0 t+g1 t) =
           (∫ t in (0:ℝ)..1, g0 t)+(∫ t in (0:ℝ)..1, g1 t) :=
          intervalIntegral.integral_add (h0.intervalIntegrable 0 1) (h1.intervalIntegrable 0 1)
        rw [h,e0,add_zero]
  change (∫ t in (0:ℝ)..1, (D.base+D.pert (D.curve t)) (D.velocity t) (D.velocity t)) -
    (∫ t in (0:ℝ)..1, g0 t) = ∫ t in (0:ℝ)..1, D.terms t
  rw [step1,step2]
  ring

theorem GeodesicEdge.uniform_error (D : GeodesicEdge E) (a κ M : ℝ)
    (ha : 0≤a) (hk : 0≤κ) (small : a*κ≤1)
    (edge : ‖D.e‖≤a) (base : ‖D.base‖≤M)
    (vel : ∀ t ∈ Icc (0:ℝ) 1, ‖D.dδ t‖≤a^2*κ)
    (pbound : ∀ t ∈ Icc (0:ℝ) 1, ‖D.pert (D.curve t)‖≤a*κ)
    (posLip : ∀ t ∈ Icc (0:ℝ) 1,
      ‖D.pert (D.curve t)-D.pert (straight D.start D.e t)‖≤a^2*κ^2) :
    |edgeEnergy (fun x => D.base+D.pert x) D.curve D.velocity -
      edgeEnergy (fun x => D.base+D.pert x) (straight D.start D.e) (fun _ => D.e)| ≤
        (M+4)*a^4*κ^2 := by
  rw [D.energy_remainder,←Real.norm_eq_abs]
  have hM : 0≤M := (norm_nonneg D.base).trans base
  have hk₂ : 0≤a^2*κ := mul_nonneg (sq_nonneg _) hk
  have hr (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) : ‖D.terms t‖≤(M+4)*a^4*κ^2 := by
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    let v := D.dδ t
    let p := D.pert (D.curve t)
    let q := D.pert (straight D.start D.e t)
    have h0 : |D.base v v|≤M*(a^2*κ)*(a^2*κ) :=
      (bilinear_bound _ _ _).trans
        (mul_le_mul (mul_le_mul base (vel t ht) (norm_nonneg _) hM)
          (vel t ht) (norm_nonneg _) (mul_nonneg hM hk₂))
    have h1 : |(p-q) D.e D.e| ≤ (a^2*κ^2)*a*a :=
      (bilinear_bound _ _ _).trans
        (mul_le_mul (mul_le_mul (posLip t ht) edge (norm_nonneg _) (by positivity))
          edge (norm_nonneg _) (by positivity))
    have h2 : |p D.e v|≤(a*κ)*a*(a^2*κ) :=
      (bilinear_bound _ _ _).trans
        (mul_le_mul (mul_le_mul (pbound t ht) edge (norm_nonneg _) (mul_nonneg ha hk))
          (vel t ht) (norm_nonneg _) (by positivity))
    have h3 : |p v v|≤(a*κ)*(a^2*κ)*(a^2*κ) :=
      (bilinear_bound _ _ _).trans
        (mul_le_mul (mul_le_mul (pbound t ht) (vel t ht) (norm_nonneg _) (mul_nonneg ha hk))
          (vel t ht) (norm_nonneg _) (by positivity))
    have h3' : |p v v|≤(a^2*κ)*(a^2*κ) := by
      exact h3.trans (by
        have m : (a*κ)*(a^2*κ)*(a^2*κ)=(a*κ)*((a^2*κ)*(a^2*κ)) := by ring
        rw [m]
        exact mul_le_of_le_one_left (mul_nonneg hk₂ hk₂) small)
    rw [Real.norm_eq_abs]
    change |D.base v v+(p-q) D.e D.e+2*p D.e v+p v v|≤(M+4)*a^4*κ^2
    calc
      _ ≤ |D.base v v|+|(p-q) D.e D.e|+2*|p D.e v|+|p v v| := by
        have h := abs_add_le (D.base v v+(p-q) D.e D.e+2*p D.e v) (p v v)
        apply h.trans; gcongr
        have h := abs_add_le (D.base v v+(p-q) D.e D.e) (2*p D.e v)
        apply h.trans
        rw [abs_mul (2:ℝ),abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
        gcongr
        exact abs_add_le _ _
      _ ≤ M*(a^2*κ)*(a^2*κ)+(a^2*κ^2)*a*a+2*((a*κ)*a*(a^2*κ))+(a^2*κ)*(a^2*κ) := by
        gcongr
      _ = (M+4)*a^4*κ^2 := by ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1) (fun t ht => hr t (uIoc_subset_uIcc ht))
end
end SAQG.Sections.Gravity

namespace SAQG.Sections.Gravity
open Set MeasureTheory
open scoped Interval
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Uniform bound on the physical coordinate acceleration and affine endpoint
matching imply uniform position/velocity error. This avoids assuming a point
where all velocity components vanish simultaneously. -/
theorem GeodesicEdge.deviation_from_acceleration (D : GeodesicEdge E) (C : ℝ) (hC : 0≤C)
    (acc : ℝ → E) (hacc : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt D.dδ (acc t) t)
    (bound : ∀ t ∈ Icc (0:ℝ) 1, ‖acc t‖≤C) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖D.dδ t‖≤C ∧ ‖D.δ t‖≤C := by
  have hdist (s t : ℝ) (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
      ‖D.dδ t-D.dδ s‖≤C := by
    have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hacc t ht).hasDerivWithinAt) bound (convex_Icc (0:ℝ) 1) hs ht
    have hst : ‖t-s‖≤1 := by
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
    exact hv.trans (by simpa using mul_le_mul_of_nonneg_left hst hC)
  have hvInt : IntervalIntegrable D.dδ volume 0 1 := D.cv.intervalIntegrable _ _
  have dvIntegral : (∫ x in (0:ℝ)..1, D.dδ x)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => D.deriv t (by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht)) hvInt,
      D.ends.1,D.ends.2,sub_zero]
  have vb (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖D.dδ t‖≤C := by
    have cInt : IntervalIntegrable (fun _ => D.dδ t) volume 0 1 := intervalIntegrable_const
    have ist : (∫ x in (0:ℝ)..1, D.dδ t-D.dδ x)=D.dδ t := by
      rw [intervalIntegral.integral_sub cInt hvInt,dvIntegral,sub_zero,intervalIntegral.integral_const]
      simp
    rw [←ist]
    have q := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
      (fun x hx => hdist x t (by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using uIoc_subset_uIcc hx) ht)
    simpa using q
  intro t ht
  refine ⟨vb t ht,?_⟩
  have his : (∫ x in (0:ℝ)..t, D.dδ x)=D.δ t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => D.deriv s (by
        rw [uIcc_of_le ht.1] at hs
        exact ⟨hs.1,hs.2.trans ht.2⟩)) (D.cv.intervalIntegrable _ _),
      D.ends.1,sub_zero]
  rw [←his]
  have lim := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t)
    (fun x hx => vb x (by
      have h := uIoc_subset_uIcc hx
      rw [uIcc_of_le ht.1] at h
      exact ⟨h.1,h.2.trans ht.2⟩))
  exact lim.trans (by simp [abs_of_nonneg ht.1]; nlinarith [ht.2])

/-- The stationarity input is a Christoffel ODE along the given chart
geodesic. A bounded connection and small coordinate speed give the explicit
O(a²κ) second derivative needed by the endpoint estimate. Existence, uniqueness
and uniform dependence of the BVP are not part of this theorem. -/
theorem GeodesicEdge.christoffel_deviation (D : GeodesicEdge E) (a κ : ℝ)
    (ha : 0≤a) (hκ : 0≤κ) (Γ : ℝ → E →L[ℝ] E →L[ℝ] E)
    (acc : ℝ → E) (hacc : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt D.dδ (acc t) t)
    (geodesic : ∀ t ∈ Icc (0:ℝ) 1, acc t = -(Γ t (D.velocity t) (D.velocity t)))
    (conn : ∀ t ∈ Icc (0:ℝ) 1, ‖Γ t‖≤κ)
    (speed : ∀ t ∈ Icc (0:ℝ) 1, ‖D.velocity t‖≤a) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖D.dδ t‖≤κ*a*a ∧ ‖D.δ t‖≤κ*a*a := by
  apply D.deviation_from_acceleration (κ*a*a) (by positivity) acc hacc
  intro t ht
  rw [geodesic t ht,norm_neg]
  let v := D.velocity t
  have A : ‖Γ t v‖≤κ*a :=
    ((Γ t).le_opNorm v).trans (mul_le_mul (conn t ht) (speed t ht) (norm_nonneg _) hκ)
  exact ((Γ t v).le_opNorm v).trans (mul_le_mul A (speed t ht) (norm_nonneg _) (mul_nonneg hκ ha))
end
end SAQG.Sections.Gravity

namespace SAQG.Sections.Gravity
open Set MeasureTheory Filter Topology
open scoped Interval
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The straight comparison is exactly the affine edge contraction integral
used in flat Regge interpolation. -/
theorem straight_sample_split (G : EdgeMetric E) (k : E → EdgeMetric E) (hk : Continuous k)
    (s e : E) :
    edgeEnergy (fun x => G+k x) (straight s e) (fun _ => e) =
    G e e + ∫ t in (0:ℝ)..1, k (straight s e t) e e := by
  have he : Continuous (fun _ : ℝ => e) := continuous_const
  have hst : Continuous (straight s e) := by
    unfold straight; exact continuous_const.add (continuous_id.smul continuous_const)
  have kp : Continuous (fun t => k (straight s e t) e e) := ((hk.comp hst).clm_apply he).clm_apply he
  unfold edgeEnergy
  simp only [edge_add_apply]
  have eq := intervalIntegral.integral_add (f:=fun _ : ℝ => G e e)
    (g:=fun t => k (straight s e t) e e) (a:=0) (b:=1) (μ:=volume)
    intervalIntegrable_const (kp.intervalIntegrable _ _)
  rw [eq,intervalIntegral.integral_const]
  simp

theorem normalized_length_jet (D : GeodesicEdge E) (a κ M : ℝ)
    (ha : 0<a) (hk : 0≤κ) (small : a*κ≤1)
    (edge : ‖D.e‖≤a) (base : ‖D.base‖≤M)
    (vel : ∀ t ∈ Icc (0:ℝ) 1, ‖D.dδ t‖≤a^2*κ)
    (pbound : ∀ t ∈ Icc (0:ℝ) 1, ‖D.pert (D.curve t)‖≤a*κ)
    (posLip : ∀ t ∈ Icc (0:ℝ) 1,
      ‖D.pert (D.curve t)-D.pert (straight D.start D.e t)‖≤a^2*κ^2) :
    |(edgeEnergy (fun x => D.base+D.pert x) D.curve D.velocity -
      (D.base D.e D.e + ∫ t in (0:ℝ)..1, D.pert (straight D.start D.e t) D.e D.e))/a^2|
      ≤ (M+4)*a^2*κ^2 := by
  have h := D.uniform_error a κ M ha.le hk small edge base vel pbound posLip
  rw [straight_sample_split D.base D.pert D.cpert] at h
  rw [abs_div,abs_of_nonneg (sq_nonneg a)]
  apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
  convert h using 1; ring

/-- Differentiability at the flat value from a genuinely quadratic remainder,
not by identifying the geodesic energy with the straight comparison. -/
theorem first_variation_from_energy_bound (F : ℝ → ℝ) (F₀ D C r : ℝ)
    (hr : 0<r) (hC : 0≤C)
    (bound : ∀ t, |t|<r → |F t-(F₀+t*D)|≤C*t^2) : HasDerivAt F D 0 := by
  have hz : F 0=F₀ := by
    have h := bound 0 (by simpa)
    simp only [zero_mul,add_zero,zero_pow (by decide : (2:Nat)≠0),mul_zero] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  let s := min r (ε/(C+1))
  have hs : 0<s := lt_min hr (div_pos hε (by linarith))
  have ev : ∀ᶠ t : ℝ in 𝓝 0, t∈Metric.ball 0 s := Metric.ball_mem_nhds _ hs
  filter_upwards [ev] with t ht
  have hts : |t|<s := by simpa [Metric.mem_ball,Real.dist_eq] using ht
  have htr : |t|<r := hts.trans_le (min_le_left _ _)
  have hte : |t|<ε/(C+1) := hts.trans_le (min_le_right _ _)
  have hm : |t| *(C+1)<ε := (lt_div_iff₀ (show 0<C+1 by linarith)).mp hte
  have hc : C* |t|≤ε := by linarith [abs_nonneg t]
  have ht₂ : C*t^2 ≤ ε* |t| := by
    calc
      C*t^2 = C* |t| * |t| := by rw [←sq_abs t]; ring
      _ ≤ ε* |t| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  simp only [zero_add,hz,smul_eq_mul,Real.norm_eq_abs]
  calc
    |F t-F₀-t*D| = |F t-(F₀+t*D)| := by congr 1; ring
    _ ≤ C*t^2 := bound t htr
    _ ≤ ε* |t| := ht₂
end
end SAQG.Sections.Gravity

namespace SAQG.Sections.Gravity
open Set MeasureTheory
open scoped Interval
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Parameter-varying physical edges with the same affine endpoint pair. The
metric is genuinely G+t k; deviation and Lipschitz data are scaled with |t|
and can be supplied by the previous Christoffel theorem. No differentiability
of the energy or equality of the path and straight energies is assumed. -/
structure FlatEdgeFamily (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  data : ℝ → GeodesicEdge E
  G : EdgeMetric E
  k : E → EdgeMetric E
  s : E
  e : E
  a : ℝ
  κ : ℝ
  M : ℝ
  r : ℝ
  positive_r : 0<r
  nonneg_a : 0≤a
  nonneg_κ : 0≤κ
  scale : a*κ*r≤1
  size_e : ‖e‖≤a
  size_G : ‖G‖≤M
  continuous_k : Continuous k
  fixed_base : ∀ t, (data t).base=G
  fixed_start : ∀ t, (data t).start=s
  fixed_e : ∀ t, (data t).e=e
  perturb : ∀ t x, (data t).pert x=t • k x
  close_velocity : ∀ t, |t|<r → ∀ u ∈ Icc (0:ℝ) 1, ‖(data t).dδ u‖≤a^2*(κ*|t|)
  metric_bound : ∀ t, |t|<r → ∀ u ∈ Icc (0:ℝ) 1, ‖(data t).pert ((data t).curve u)‖≤a*(κ*|t|)
  path_error : ∀ t, |t|<r → ∀ u ∈ Icc (0:ℝ) 1,
    ‖(data t).pert ((data t).curve u)-(data t).pert (straight s e u)‖≤a^2*(κ*|t|)^2

def FlatEdgeFamily.energy (A : FlatEdgeFamily E) (t : ℝ) : ℝ :=
  edgeEnergy (fun x => (A.data t).base+(A.data t).pert x) (A.data t).curve (A.data t).velocity

private theorem edge_smul_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (t : ℝ) (f : E →L[ℝ] V) (x : E) : (t • f) x=t • (f x) := rfl

theorem FlatEdgeFamily.variation (A : FlatEdgeFamily E) :
    HasDerivAt A.energy (∫ u in (0:ℝ)..1, A.k (straight A.s A.e u) A.e A.e) 0 := by
  apply first_variation_from_energy_bound _ (A.G A.e A.e) _
    ((A.M+4)*A.a^4*A.κ^2) A.r A.positive_r (by have := (norm_nonneg A.G).trans A.size_G; positivity)
  intro t ht
  have hκ : 0≤A.κ*|t| := mul_nonneg A.nonneg_κ (abs_nonneg _)
  have hsmall : A.a*(A.κ*|t|)≤1 := by
    have h := mul_le_mul_of_nonneg_left ht.le (mul_nonneg A.nonneg_a A.nonneg_κ)
    exact (le_trans (by nlinarith) A.scale)
  have de := (A.data t).uniform_error A.a (A.κ*|t|) A.M A.nonneg_a hκ hsmall
    (by rw [A.fixed_e]; exact A.size_e) (by rw [A.fixed_base]; exact A.size_G)
    (A.close_velocity t ht) (A.metric_bound t ht) (by
      intro u hu; rw [A.fixed_start,A.fixed_e]; exact A.path_error t ht u hu)
  rw [straight_sample_split (A.data t).base (A.data t).pert (A.data t).cpert,
    A.fixed_base,A.fixed_e,A.fixed_start] at de
  simp only [A.perturb,edge_smul_apply,smul_eq_mul,intervalIntegral.integral_const_mul] at de
  change |edgeEnergy (fun x => (A.data t).base + (A.data t).pert x) (A.data t).curve (A.data t).velocity -
    (A.G A.e A.e+t*(∫ u in (0:ℝ)..1, A.k (straight A.s A.e u) A.e A.e))|≤_
  simp only [A.fixed_base,A.perturb]
  refine de.trans ?_
  rw [mul_pow,sq_abs]
  ring_nf
  exact le_rfl
end
end SAQG.Sections.Gravity
