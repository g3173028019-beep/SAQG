import Gravity.Section08ChartedPhysicalLengths

/-! Pull the actual solved original BVP path into a normal chart. Its
coordinate acceleration is derived from the two genuine Koszul laws.
The original signed physical energy differs from the new straight
moment by fourth order, without constructing a second target history. -/
namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set Filter MeasureTheory GeodesicEdge GeodesicBVP ReggeInterpolation AffineStar
open scoped Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 2600000

variable {P : Type}

def UniformChart.retainedChartCurve (U : UniformChart P Coord) (p : P) (Ψ : Coord→Coord) (t : ℝ) : Coord :=
  Ψ (U.physicalCurve p t)

def UniformChart.retainedChartVelocity (U : UniformChart P Coord) (p : P) (Ψ : Coord→Coord) (t : ℝ) : Coord :=
  fderiv ℝ Ψ (U.physicalCurve p t) (U.physicalVelocity p t)

theorem UniformChart.retained_chart_path_true_acceleration
    (U : UniformChart P Coord) (p : P) (Ψ : Coord→Coord) (hΨ : ContDiff ℝ 2 Ψ)
    (g' : Coord→EdgeMetric Coord) (Γ' : Coord→Connection Coord)
    (geom : ∀ t : UnitParam,
      let x := U.physicalCurve p t
      let g := fun x=>U.g (p,x)
      DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ g' (Ψ x) ∧
      (∀ᶠ z in 𝓝 x,g z=chartPullbackEdgeMetric (fderiv ℝ Ψ z) (g' (Ψ z))) ∧
      (∀ a b,g' (Ψ x) a b=g' (Ψ x) b a) ∧ Function.Injective (g' (Ψ x)) ∧
      Function.Surjective (fderiv ℝ Ψ x) ∧ MetricKoszulAt g (fun y=>U.Γ (p,y)) x ∧
      MetricKoszulAt g' Γ' (Ψ x)) (t : UnitParam) :
    let v := U.retainedChartVelocity p Ψ t
    HasDerivAt (U.retainedChartVelocity p Ψ) (-(Γ' (U.retainedChartCurve p Ψ t) v v)) t := by
  intro w
  let x := U.physicalCurve p t
  let v := U.physicalVelocity p t
  let J := fderiv ℝ Ψ x
  let J₂ := fderiv ℝ (fderiv ℝ Ψ) x
  obtain ⟨hg,hg',hm,hS,hND,hJ,K,K'⟩ := geom t
  have HX : ContDiffAt ℝ 2 Ψ x := hΨ.contDiffAt
  have DF := (HX.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiableAt
    (by norm_num : (1:ℕ∞ω)≠0)
  have DJ : HasDerivAt (fun s=>fderiv ℝ Ψ (U.physicalCurve p s)) (J₂ v) t :=
    DF.hasFDerivAt.comp_hasDerivAt (t : ℝ) (U.physicalCurve_deriv p t)
  have dv := U.physicalVelocity_deriv p t
  have U' := DJ.clm_apply dv
  have H := actual_koszul_geodesic_chart_law (fun x=>U.g (p,x)) g' (fun y=>U.Γ (p,y)) Γ'
    Ψ x hΨ.contDiffAt hg hg' hm hS hND hJ K K' v v
  change J (U.Γ (p,x) v v)=J₂ v v+Γ' (Ψ x) (J v) (J v) at H
  change HasDerivAt (U.retainedChartVelocity p Ψ) (J₂ v v+J (-(U.Γ (p,x) v v))) t at U'
  rw [map_neg,H] at U'
  convert U' using 1
  change -(Γ' (Ψ x) (J v) (J v))=J₂ v v+ -(J₂ v v+Γ' (Ψ x) (J v) (J v))
  abel

theorem UniformChart.retained_chart_fixed_endpoint_path_error
    (U : UniformChart P Coord) (p : P) (Ψ : Coord→Coord) (hΨ : ContDiff ℝ 2 Ψ)
    (g' : Coord→EdgeMetric Coord) (Γ' : Coord→Connection Coord) (cG : Continuous g')
    (symm : ∀ x,SymEdge (g' x))
    (geom : ∀ t : UnitParam,
      let x := U.physicalCurve p t
      let g := fun x=>U.g (p,x)
      DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ g' (Ψ x) ∧
      (∀ᶠ z in 𝓝 x,g z=chartPullbackEdgeMetric (fderiv ℝ Ψ z) (g' (Ψ z))) ∧
      (∀ a b,g' (Ψ x) a b=g' (Ψ x) b a) ∧ Function.Injective (g' (Ψ x)) ∧
      Function.Surjective (fderiv ℝ Ψ x) ∧ MetricKoszulAt g (fun y=>U.Γ (p,y)) x ∧
      MetricKoszulAt g' Γ' (Ψ x))
    (a κ M : ℝ) (ha : 0≤a) (hk : 0≤κ) (small : a*κ≤1)
    (start fin : Coord) (h₀ : Ψ (U.origin p)=start) (h₁ : Ψ (U.origin p+U.scale p • U.direction p)=fin)
    (chord : ‖fin-start‖≤a) (base : ‖g' start‖≤M)
    (spd : ∀ t : UnitParam,‖U.retainedChartVelocity p Ψ t‖≤a)
    (conn : ∀ t : UnitParam,‖Γ' (U.retainedChartCurve p Ψ t)‖≤κ)
    (lip : ∀ t : UnitParam,
      let γ := U.retainedChartCurve p Ψ t
      let σ := straight start (fin-start) t
      ‖g' γ-g' start‖≤(κ/2)*‖γ-start‖ ∧ ‖g' γ-g' σ‖≤κ*‖γ-σ‖) :
    |U.physicalEnergy p-edgeEnergy g' (straight start (fin-start)) (fun _=>fin-start)|≤(M+4)*a^4*κ^2 := by
  let γ := U.retainedChartCurve p Ψ
  let v := U.retainedChartVelocity p Ψ
  let e := fin-start
  let σ := straight start e
  have C : Continuous (U.physicalCurve p) :=
    continuous_const.add (((continuous_const.add (continuous_id.smul continuous_const)).add
      (U.tube p).solves.cont_pos).const_smul (U.scale p))
  have V : Continuous (U.physicalVelocity p) :=
    (continuous_const.add (U.tube p).solves.cont_vel).const_smul (U.scale p)
  have cγ : Continuous γ := hΨ.continuous.comp C
  have cv : Continuous v :=
    (((hΨ.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).continuous).comp C).clm_apply V
  have γ₀ : γ 0=start := by change Ψ (U.physicalCurve p 0)=_; rw [(U.physicalCurve_ends p).1,h₀]
  have γ₁ : γ 1=fin := by change Ψ (U.physicalCurve p 1)=_; rw [(U.physicalCurve_ends p).2,h₁]
  have cp : Continuous (fun x : Coord=>g' x-g' start) := by
    have htrans : LipschitzWith 1 (fun k : EdgeMetric Coord=>k-g' start) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
      have h : (x-g' start)-(y-g' start)=x-y := by abel
      rw [h]
    exact htrans.continuous.comp cG
  have cσ : Continuous σ := continuous_const.add (continuous_id.smul continuous_const)
  have DD (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt (fun t=>γ t-σ t) (v t-e) t := by
    have H := (hΨ.differentiable (by norm_num : (2:ℕ∞ω)≠0) (U.physicalCurve p t)).hasFDerivAt
    have Hγ : HasDerivAt γ (v t) t := H.comp_hasDerivAt t (U.physicalCurve_deriv p ⟨t,ht⟩)
    exact Hγ.sub (straight_deriv _ _ _)
  have ends : γ 0-σ 0=0 ∧ γ 1-σ 1=0 := by
    constructor
    · simp [σ,straight,γ₀]
    · simp [σ,straight,e,γ₁]
  let D : GeodesicEdge Coord :=
    ⟨start,e,g' start,fun x=>g' x-g' start,fun t=>γ t-σ t,fun t=>v t-e,
      symm start,fun x u w=>by change g' x u w-g' start u w=g' x w u-g' start w u; rw [symm x u w,symm start u w],
      cp,cγ.sub cσ,cv.sub continuous_const,DD,ends⟩
  have Dg (x : Coord) : D.base+D.pert x=g' x := by change g' start+(g' x-g' start)=g' x; abel
  have Dc (t : ℝ) : D.curve t=γ t := by change σ t+(γ t-σ t)=_; abel
  have Dv (t : ℝ) : D.velocity t=v t := by change e+(v t-e)=_; abel
  have dev := D.christoffel_deviation a κ ha hk (fun t=>Γ' (γ t)) (fun t=>-(Γ' (γ t) (v t) (v t)))
    (fun t ht=>(U.retained_chart_path_true_acceleration p Ψ hΨ g' Γ' geom ⟨t,ht⟩).sub_const e)
    (fun t _=>by rw [Dv]) (fun t ht=>conn ⟨t,ht⟩) (fun t ht=>by rw [Dv]; exact spd ⟨t,ht⟩)
  have γSize (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖γ t-start‖≤2*a := by
    have S : ‖σ t-start‖≤a := by
      change ‖start+t • e-start‖≤a
      rw [show start+t • e-start=t • e by abel,norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg e) ht.2).trans chord
    have Q : κ*a*a≤a := by
      have H := mul_le_mul_of_nonneg_right small ha
      simpa only [mul_comm a κ,one_mul] using H
    rw [show γ t-start=(γ t-σ t)+(σ t-start) by abel]
    exact (norm_add_le _ _).trans ((add_le_add ((dev t ht).2.trans Q) S).trans_eq (by ring))
  have e0 := D.uniform_error a κ M ha hk small chord base
    (fun t ht=>(dev t ht).1.trans_eq (by ring))
    (fun t ht=>by
      change ‖g' (D.curve t)-g' start‖≤a*κ
      rw [Dc]
      exact (((lip ⟨t,ht⟩).1.trans (mul_le_mul_of_nonneg_left (γSize t ht) (by positivity))).trans_eq (by ring)))
    (fun t ht=>by
      change ‖(g' (D.curve t)-g' start)-(g' (σ t)-g' start)‖≤a^2*κ^2
      rw [Dc,show (g' (γ t)-g' start)-(g' (σ t)-g' start)=g' (γ t)-g' (σ t) by abel]
      exact (((lip ⟨t,ht⟩).2.trans (mul_le_mul_of_nonneg_left (dev t ht).2 hk)).trans_eq (by ring)))
  have E : U.physicalEnergy p=edgeEnergy g' γ v := by
    unfold UniformChart.physicalEnergy edgeEnergy
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have metric := (geom ⟨t,ht⟩).2.2.1.self_of_nhds
    change U.g (p,U.physicalCurve p t)=chartPullbackEdgeMetric (fderiv ℝ Ψ (U.physicalCurve p t)) (g' (γ t)) at metric
    change U.g (p,U.physicalCurve p t) (U.physicalVelocity p t) (U.physicalVelocity p t)=g' (γ t) (v t) (v t)
    rw [metric,chartPullbackEdgeMetric_apply]
    rfl
  rw [E]
  have eC : D.curve=γ := funext Dc
  have eV : D.velocity=v := funext Dv
  simpa only [Dg,eC,eV,D,e] using e0

#print axioms UniformChart.retained_chart_path_true_acceleration
#print axioms UniformChart.retained_chart_fixed_endpoint_path_error
end
end SAQG.Sections.Gravity.GeodesicRescaled
