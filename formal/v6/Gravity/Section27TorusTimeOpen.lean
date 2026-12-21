import Gravity.Section27TorusTimeSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! General open-time classical regularity for the canonical flat
spatial inverse. At each time use a compactly supported smooth cutoff
only for uniform estimates. The globally defined solution is the
single original Fourier series, not a choice of pointwise solutions. -/
namespace SAQG.Gravity.Section27Fourier
open MeasureTheory Complex Function Set Filter Metric
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 2600000

def canonicalRealTimeSolution (F : SpaceTime→ℝ) (L : Plane) (p : SpaceTime) : ℝ :=
  (timedComplexSolution (fun q=>Complex.ofReal (F q)) L p).re

theorem canonicalRealTimeSolution_slice_congr
    (F G : SpaceTime→ℝ) (L : Plane) (t : ℝ) (Eq : ∀ x : Plane, F (t,x)=G (t,x)) :
    (fun x : Plane=>canonicalRealTimeSolution F L (t,x)) =
      (fun x : Plane=>canonicalRealTimeSolution G L (t,x)) := by
  have A : (fun y : Plane=>Complex.ofReal (F (t,y))) =
      (fun y : Plane=>Complex.ofReal (G (t,y))) := funext (fun y=>congrArg Complex.ofReal (Eq y))
  funext x
  unfold canonicalRealTimeSolution
  apply congrArg Complex.re
  unfold timedComplexSolution
  apply tsum_congr
  intro n
  exact congrArg (fun f : Plane→ℂ=>poissonCoeff f L n • mode n x) A

/-- A real smooth time cutoff equal to one near the chosen time
keeps the exact spatial mean condition and produces globally smooth
compact-time data without assuming a smooth extension outside I. -/
theorem actual_time_cutoff_preparation
    (F : SpaceTime→ℝ) (I : Set ℝ) (Iopen : IsOpen I)
    (H : ContDiffOn ℝ ∞ F (I ×ˢ (univ : Set Plane)))
    (P : ∀ t∈I, LatticePeriodic (fun x=>F (t,x)))
    (Z : ∀ t∈I, (∫ x in unitSquare,F (t,x))=0)
    (t₀ : ℝ) (T₀ : t₀∈I) :
    ∃ (G : SpaceTime→ℝ) (R ε : ℝ), 0<ε ∧
      ContDiff ℝ ∞ G ∧ SpatiallyPeriodic G ∧ TimeSlab R G ∧
      (∀ t : ℝ, (∫ x in unitSquare,G (t,x))=0) ∧
      ∀ t∈ball t₀ ε,∀ x : Plane,G (t,x)=F (t,x) := by
  obtain ⟨r,hr,hI⟩ := Metric.isOpen_iff.1 Iopen t₀ T₀
  let b : ContDiffBump t₀ := ⟨r/4,r/2,by positivity,by linarith⟩
  let G := fun p : SpaceTime=>b p.1 * F p
  have Outside (t : ℝ) (T : t∉I) : b t=0 := by
    apply b.zero_of_le_dist
    change r/2≤dist t t₀
    apply not_lt.1
    intro E
    exact T (hI (mem_ball.2 (E.trans (by linarith))))
  have HG : ContDiff ℝ ∞ G := by
    apply contDiff_iff_contDiffAt.2
    intro p
    by_cases T : p.1∈I
    · have J : p∈I ×ˢ (univ : Set Plane) := ⟨T,mem_univ _⟩
      have HO : IsOpen (I ×ˢ (univ : Set Plane)) := Iopen.prod isOpen_univ
      exact ((b.contDiff.comp contDiff_fst).contDiffAt).mul (H.contDiffAt (HO.mem_nhds J))
    · have C : p.1∉closedBall t₀ (r/2) := by
        intro J
        exact T (hI (mem_ball.2 ((mem_closedBall.1 J).trans_lt (by linarith))))
      have E : G =ᶠ[𝓝 p] (fun _ : SpaceTime=>0) := by
        have V : IsOpen (Prod.fst ⁻¹' ((closedBall t₀ (r/2))ᶜ : Set ℝ) : Set SpaceTime) :=
          isClosed_closedBall.isOpen_compl.preimage continuous_fst
        filter_upwards [V.mem_nhds C] with q Q
        have L : r/2≤dist q.1 t₀ := (not_le.1 fun Y=>Q (mem_closedBall.2 Y)).le
        unfold G
        rw [b.zero_of_le_dist L,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq E
  refine ⟨G,|t₀|+r,r/4,by positivity,HG,?_,?_,?_,?_⟩
  · intro t k x
    by_cases T : t∈I
    · change b t*F (t,x+lattice k)=b t*F (t,x)
      exact congrArg (fun y : ℝ=>b t*y) (P t T k x)
    · simp [G,Outside t T]
  · intro p J
    have E : r/2≤dist p.1 t₀ := by
      apply not_lt.1
      intro P'
      apply J
      rw [Real.dist_eq] at P'
      have U : |p.1|≤|p.1-t₀|+|t₀| := by
        calc
          |p.1| = |(p.1-t₀)+t₀| := by rw [sub_add_cancel]
          _ ≤ _ := abs_add_le _ _
      obtain ⟨A,B⟩ := abs_le.1 (show |p.1|≤|t₀|+r by linarith)
      exact ⟨A,B⟩
    simp only [G,b.zero_of_le_dist E,zero_mul]
  · intro t
    change (∫ x in unitSquare,b t*F (t,x))=0
    rw [integral_const_mul]
    by_cases T : t∈I
    · rw [Z t T,mul_zero]
    · rw [Outside t T,zero_mul]
  · intro t T x
    have B : b t=1 := b.one_of_mem_closedBall (mem_closedBall.2 (mem_ball.1 T).le)
    change b t*F (t,x)=F (t,x)
    rw [B,one_mul]

/-- Exact jointly smooth solution of the spatial Poisson equation on
an arbitrary open time set, with an independently zero spatial mean
at every time. A single canonical function is constructed; auxiliary
time cutoffs are used only in the proof of joint smoothness. -/
theorem actual_real_timeRectangularPoisson (F : SpaceTime→ℝ) (I : Set ℝ) (Iopen : IsOpen I)
    (H : ContDiffOn ℝ ∞ F (I ×ˢ (univ : Set Plane)))
    (P : ∀ t∈I, LatticePeriodic (fun x=>F (t,x)))
    (Z : ∀ t∈I, (∫ x in unitSquare,F (t,x))=0)
    (L : Plane) (Lpos : ∀ i,0<L i) :
    let U := canonicalRealTimeSolution F L
    ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Plane)) ∧
      ∀ t∈I, LatticePeriodic (fun x=>U (t,x)) ∧ ContDiff ℝ ∞ (fun x=>U (t,x)) ∧
        ∀ x, rectangularLap L (fun y=>U (t,y)) x=F (t,x) := by
  intro U
  have Cut (t : ℝ) (T : t∈I) :
      ∃ G : SpaceTime→ℝ, ∃ ε>0,
        ContDiff ℝ ∞ (canonicalRealTimeSolution G L) ∧
        (∀ u∈ball t ε,∀ x : Plane,G (u,x)=F (u,x)) ∧
        LatticePeriodic (fun x=>canonicalRealTimeSolution G L (t,x)) ∧
        ContDiff ℝ ∞ (fun x=>canonicalRealTimeSolution G L (t,x)) ∧
        ∀ x, rectangularLap L (fun y=>canonicalRealTimeSolution G L (t,y)) x=G (t,x) := by
    obtain ⟨G,R,ε,Eps,HG,PG,SG,ZG,EG⟩ := actual_time_cutoff_preparation F I Iopen H P Z t T
    let Gc := fun p=>Complex.ofReal (G p)
    have CG : ContDiff ℝ ∞ Gc := Complex.ofRealCLM.contDiff.comp HG
    have CP : SpatiallyPeriodic Gc := fun t k x=>congrArg Complex.ofReal (PG t k x)
    have CS : TimeSlab R Gc := fun p Q=>by unfold Gc; rw [SG p Q,Complex.ofReal_zero]
    have CZ : timedCoeff Gc 0 t=0 := by
      change sourceCoeff (complexify (fun x=>G (t,x))) 0=0
      unfold sourceCoeff
      rw [coeff_zero_complexify,meanReal_eq_unitSquare _ (PG t),ZG t,Complex.ofReal_zero]
    obtain ⟨VP,VH,VE⟩ := timedComplexSolution_actual_spatial_equation Gc CG CP L Lpos t CZ
    refine ⟨G,ε,Eps,Complex.reCLM.contDiff.comp
      (timedComplexSolution_joint_smooth Gc CG CP CS L Lpos),EG,
      fun k x=>congrArg Complex.re (VP k x),Complex.reCLM.contDiff.comp VH,fun x=>?_⟩
    change rectangularLap L (fun y=>(timedComplexSolution Gc L (t,y)).re) x=G (t,x)
    rw [rectangularLap_re L _ (VH.of_le (by simp)),VE]
    exact Complex.ofReal_re (G (t,x))
  constructor
  · apply (Iopen.prod isOpen_univ).contDiffOn_iff.2
    intro p Pp
    obtain ⟨G,ε,Eps,CG,EG,_⟩ := Cut p.1 Pp.1
    have O : IsOpen (Prod.fst ⁻¹' ball p.1 ε : Set SpaceTime) :=
      isOpen_ball.preimage continuous_fst
    have E : U =ᶠ[𝓝 p] canonicalRealTimeSolution G L := by
      have V : p ∈ (Prod.fst ⁻¹' ball p.1 ε : Set SpaceTime) :=
        show p.1 ∈ ball p.1 ε from mem_ball_self Eps
      filter_upwards [O.mem_nhds V] with q Q
      exact congrFun (canonicalRealTimeSolution_slice_congr F G L q.1
        (fun x=>(EG q.1 Q x).symm)) q.2
    exact CG.contDiffAt.congr_of_eventuallyEq E
  · intro t T
    obtain ⟨G,ε,Eps,_,EG,PG,HG,VE⟩ := Cut t T
    have E : (fun x=>U (t,x))=(fun x=>canonicalRealTimeSolution G L (t,x)) :=
      canonicalRealTimeSolution_slice_congr F G L t (fun x=>(EG t (mem_ball_self Eps) x).symm)
    rw [E]
    exact ⟨PG,HG,fun x=>(VE x).trans (EG t (mem_ball_self Eps) x)⟩

/-- Same final statement with the spatial Haar mean instead of a
coordinate-square integral, since the two exact measures coincide. -/
theorem actual_real_timeRectangularPoisson_of_Haar (F : SpaceTime→ℝ)
    (I : Set ℝ) (Iopen : IsOpen I) (H : ContDiffOn ℝ ∞ F (I ×ˢ (univ : Set Plane)))
    (P : ∀ t∈I, LatticePeriodic (fun x=>F (t,x)))
    (Z : ∀ t∈I, meanReal (fun x=>F (t,x))=0) (L : Plane) (Lpos : ∀ i,0<L i) :
    let U := canonicalRealTimeSolution F L
    ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Plane)) ∧
      ∀ t∈I, LatticePeriodic (fun x=>U (t,x)) ∧ ContDiff ℝ ∞ (fun x=>U (t,x)) ∧
        ∀ x, rectangularLap L (fun y=>U (t,y)) x=F (t,x) :=
  actual_real_timeRectangularPoisson F I Iopen H P
    (fun t T=>(meanReal_eq_unitSquare _ (P t T)).symm.trans (Z t T)) L Lpos

#print axioms actual_time_cutoff_preparation
#print axioms actual_real_timeRectangularPoisson
#print axioms actual_real_timeRectangularPoisson_of_Haar

end
end SAQG.Gravity.Section27Fourier
