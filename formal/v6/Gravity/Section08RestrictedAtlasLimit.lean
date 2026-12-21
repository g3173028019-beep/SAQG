import Gravity.Section08RestrictedAtlasReference

/-! The original action's weak limit from a physically realized local
atlas. Each chart only carries its own true local cells/stars, with
inclusion of its active support and the original physical incidence
comparison. No original star outside a chart's support is assumed
to fit the same local normal ball. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes GeodesicRescaled
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 2550000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

structure ActualRestrictedChartPack
    (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2)
    (r δ Cvol Jb Lbound : ℝ) (S : ℕ)
    (Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB : ℝ) where
  Q' : ℕ→Type
  T' : ℕ→Type
  E' : ℕ→Type
  H' : ℕ→Type
  qFin : ∀ n,Fintype (Q' n)
  qDec : ∀ n,DecidableEq (Q' n)
  tFin : ∀ n,Fintype (T' n)
  eFin : ∀ n,Fintype (E' n)
  hFin : ∀ n,Fintype (H' n)
  hDec : ∀ n,DecidableEq (H' n)
  R' : PhysicalFiniteRefinement Q' T' E' H'
  G' : PhysicalGeodesicHistory R'
  P : RestrictedNormalAtlasChart G G' t z r δ Cvol Jb Lbound S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB

structure ActualRestrictedRadiusWitness
    (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (r δ Cvol Jb Lbound : ℝ) (S : ℕ)
    (Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB : ℝ) where
  J : Type
  finiteJ : Fintype J
  charts : J→ActualRestrictedChartPack G t z r δ Cvol Jb Lbound S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB
  weight : J→Coord→ℝ
  positive : ∀ j x,0≤weight j x
  partition : letI := finiteJ; ∀ x,φ x≠0→∑ j : J,weight j x=1
  weight_bulk : ∀ j x,(charts j).P.D.sourceTest x=weight j x*φ x

variable [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (H n)]

theorem original_actual_tested_weak_limit_from_restricted_atlas
    (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ)
    (C F Cvol Jb Lbound r₀ : ℝ) (hC : 0≤C) (hF : 0≤F)
    (hCvol : 0≤Cvol) (hJb : 0≤Jb) (hLbound : 0≤Lbound) (hr₀ : 0<r₀)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (testBound : ∀ n h,|φ (R.hingeSample z n h)|≤F)
    (U : Set Coord) (hU : IsCompact U) (scope : ∀ n,R.domain n⊆U)
    (a : ℕ→ℝ) (nonneg : ∀ n,0≤a n) (vanish : Tendsto a atTop (𝓝 0))
    (size : ∀ n q,(R.cell n q).S.h≤a n)
    (S : ℕ) (Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB : ℝ)
    (hμ : 0<μ) (hAb : 0≤Ab) (hStep : 0≤Step) (hRef : 0≤RefB)
    (hRem : 0≤Rem) (hGeo : 0≤Geo) (hArea : 0≤AreaB) (hDel : 0≤AreaDelta) (hLin : 0≤LinB)
    (atlas : ∀ δ>0,∀ r>0,r≤r₀ →
      Nonempty (ActualRestrictedRadiusWitness G t z φ r δ Cvol Jb Lbound S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB)) :
    Tendsto (fun n=>G.sampledAction φ z n t) atTop
      (𝓝 (∫ x,φ x*actualSmoothCoordinateCurvatureDensity (historyCoordinateComponents G t) x)) := by
  obtain ⟨δ,hδ,K,hK,W⟩ := actual_pointwise_hinge_Taylor_uniform_before_charts S Cg μ Ab 1
    Step RefB Rem Geo AreaB AreaDelta LinB hμ hAb zero_le_one hStep hRef hRem hGeo hArea hDel hLin
  let bulk := ∫ x,φ x*actualSmoothCoordinateCurvatureDensity (historyCoordinateComponents G t) x
  let Ccont := Cvol*Jb*(∫ x,|φ x|)
  have hCcont : 0≤Ccont := by
    unfold Ccont
    exact mul_nonneg (mul_nonneg hCvol hJb) (integral_nonneg fun x=>abs_nonneg _)
  have eqAction : (fun n=>G.sampledAction φ z n t)=R.testedDensity z φ (actualHingeCurvatureDensity G t) := by
    funext n
    unfold PhysicalGeodesicHistory.sampledAction PhysicalFiniteRefinement.testedDensity
    apply Finset.sum_congr rfl
    intro h _
    unfold actualHingeCurvatureDensity
    ring
  rw [eqAction]
  apply physical_adaptive_partition_two_scale R z φ (actualHingeCurvatureDensity G t)
    C K F Lbound Ccont bulk r₀ hC hK hF hLbound hCcont hr₀ shape testBound U hU scope
  intro r hr bound
  obtain ⟨P⟩ := atlas δ hδ r hr bound
  let fi : Fintype P.J := P.finiteJ
  have HS (n : ℕ) (h : H n) : (R.registry n).localHingeScale h≤a n :=
    (R.face n).localHingeScale_le_global_max (R.registry n) (a n) (size n) h
  have HWeak (j : P.J) : Tendsto
      (fun n=>∑ h : H n,P.weight j (R.hingeSample z n h)*φ (R.hingeSample z n h)*
        (P.charts j).P.extendedReference n h) atTop (𝓝 (P.charts j).P.D.linearBulk) := by
    let D := P.charts j
    let fq : ∀ n,Fintype (D.Q' n) := D.qFin
    let dq : ∀ n,DecidableEq (D.Q' n) := D.qDec
    let ft : ∀ n,Fintype (D.T' n) := D.tFin
    let fe : ∀ n,Fintype (D.E' n) := D.eFin
    let fh : ∀ n,Fintype (D.H' n) := D.hFin
    let dh : ∀ n,DecidableEq (D.H' n) := D.hDec
    have V := D.P.actual_local_reference_weak a nonneg vanish HS
    have ew (x : Coord) : D.P.D.sourceTest x=P.weight j x*φ x := P.weight_bulk j x
    simp only [ew] at V
    exact V
  have HR (j : P.J) : ∀ᶠ n in atTop,∀ h,
      P.weight j (R.hingeSample z n h)*φ (R.hingeSample z n h)≠0→
      |actualHingeCurvatureDensity G t n h-(P.charts j).P.extendedReference n h|≤
        K*r^2*(Lbound*(R.registry n).localHingeScale h)^4 := by
    let D := P.charts j
    have V := D.P.actual_local_nonlinear_remainder K hK (fun n jet h=>by
      have B := W D.G' (fun n h=>z n (D.P.ι n h)) (fun _=>1) t
        D.P.star (by intro n h; norm_num) D.P.primitive D.P.coeff r hr.le n jet h
      simpa only [actualHingeCurvatureDensity,mul_one] using B)
    have ew (x : Coord) : D.P.D.sourceTest x=P.weight j x*φ x := P.weight_bulk j x
    simp only [ew] at V
    exact V
  have CErr := actual_atlas_curvature_density_partition_remainder (historyCoordinateComponents G t)
    φ Cvol r Jb hCvol (fun j=>(P.charts j).P.D) P.weight P.positive P.weight_bulk P.partition
  exact ⟨actual_radius_comparison_from_effective_local_partition R z φ (actualHingeCurvatureDensity G t)
    r K Lbound Ccont bulk hK hLbound P.weight (fun j=>(P.charts j).P.extendedReference)
    (fun j=>(P.charts j).P.D.linearBulk) P.positive P.partition (Filter.eventually_all.mpr HR) HWeak
    (CErr.trans_eq (by unfold Ccont; ring))⟩

#print axioms original_actual_tested_weak_limit_from_restricted_atlas
end
end SAQG.Sections.Gravity.ReggeInterpolation
