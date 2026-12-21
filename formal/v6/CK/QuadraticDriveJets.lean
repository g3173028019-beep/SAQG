import CK.Uniqueness
import CK.QuasilinearLift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-! Normal jet response of an actual analytic first-order system to
a quadratic-in-normal-coordinate perturbation. The response coefficient
may vary jointly with the realized field and transverse derivatives. -/
namespace SAQG.AnalyticCK
open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 1250000
set_option linter.unusedSectionVars false
variable {X A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

def quadraticNormalDrive (H : TX X→A) (q : TX X) : A := (q.1^2/2) • H q

private theorem quadratic_scalar_jet (K : ℝ→A) (A₀ : AnalyticAt ℝ K 0) :
    iteratedDeriv 0 (fun t : ℝ=>(t^2/2)•K t) 0=0 ∧
    iteratedDeriv 1 (fun t : ℝ=>(t^2/2)•K t) 0=0 ∧
    iteratedDeriv 2 (fun t : ℝ=>(t^2/2)•K t) 0=K 0 := by
  let f:=fun t : ℝ=>t^2/2
  let g:=fun t : ℝ=>f t • K t
  have fd (t : ℝ) : HasDerivAt f t t := by
    have E := ((hasDerivAt_id t).pow 2).div_const (2:ℝ)
    convert E using 1
    · funext a;simp [f,id_eq,div_eq_mul_inv]
    · simp [id_eq]
  have fd₀ : f 0=0 := by norm_num [f]
  have Z : ∀ᶠ t in 𝓝 (0:ℝ),deriv g t=f t • deriv K t+t • K t := by
    filter_upwards [A₀.eventually_analyticAt] with t h
    exact ((fd t).smul h.differentiableAt.hasDerivAt).deriv
  have D0 := ((fd 0).smul A₀.deriv.differentiableAt.hasDerivAt).add
    ((hasDerivAt_id (0:ℝ)).smul A₀.differentiableAt.hasDerivAt)
  have D : HasDerivAt (deriv g) (K 0) 0 := by
    have E : HasDerivAt (fun t=>f t • deriv K t+t • K t) (K 0) 0 := by
      change HasDerivAt (fun t=>f t • deriv K t+t • K t) _ 0 at D0
      simpa [fd₀] using D0
    exact E.congr_of_eventuallyEq Z
  change iteratedDeriv 0 g 0=0 ∧ iteratedDeriv 1 g 0=0 ∧ iteratedDeriv 2 g 0=K 0
  refine ⟨?_,?_,?_⟩
  · simp [g,fd₀]
  · rw [iteratedDeriv_succ,iteratedDeriv_zero]
    simpa [fd₀] using Z.self_of_nhds
  · rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero]
    exact D.deriv

theorem quadratic_drive_jets (I : Set ℝ) (IO : IsOpen I) (I₀ : (0:ℝ)∈I) (x : X)
    (H : TX X→A) (HA : ∀ t∈I,AnalyticAt ℝ H (t,x)) :
    (∀ n≤1,jet eₜ n (quadraticNormalDrive H) (0,x)=0) ∧
    jet eₜ 2 (quadraticNormalDrive H) (0,x)=H (0,x) := by
  have T (t : ℝ) : AnalyticAt ℝ (fun s : ℝ=>(s,x)) t := analyticAt_id.prod analyticAt_const
  have C (t : ℝ) (ht : t∈I) : AnalyticAt ℝ (quadraticNormalDrive H) (t,x) :=
    (((analyticAt_fst : AnalyticAt ℝ Prod.fst (t,x)).pow 2).div_const (c:=2)).smul (HA t ht)
  have G := quadratic_scalar_jet (fun t=>H (t,x))
    (AnalyticAt.comp (f:=fun s : ℝ=>(s,x)) (g:=H) (HA 0 I₀) (T 0))
  have R (n : ℕ) : iteratedDeriv n (fun t=>quadraticNormalDrive H (t,x)) 0=
      jet eₜ n (quadraticNormalDrive H) (0,x):=iteratedDeriv_time_line I IO x _ C n I₀
  refine ⟨?_,(R 2).symm.trans G.2.2⟩
  intro n N
  interval_cases n
  · exact (R 0).symm.trans G.1
  · exact (R 1).symm.trans G.2.1

private theorem jet_add_actual (n : ℕ) {f g : TX X→A} {q : TX X}
    (a : ContDiffAt ℝ n f q) (b : ContDiffAt ℝ n g q) :
    jet eₜ n (fun x=>f x+g x) q=jet eₜ n f q+jet eₜ n g q := by
  have I := fun_iteratedFDerivWithin_add_apply (s:=univ) a.contDiffWithinAt b.contDiffWithinAt
    uniqueDiffOn_univ (Set.mem_univ q)
  have J := congrArg (fun D : TX X [×n]→L[ℝ]A=>D (fun _=>eₜ)) I
  simpa only [jet,iteratedFDerivWithin_univ,ContinuousMultilinearMap.add_apply] using J

theorem actual_quadratic_drive_third_normal_jet
    (I : Set ℝ) (S : Set X) (I₀ : 0∈I) (IO : IsOpen I) (SO : IsOpen S)
    (F : Lower X A→A) (H u v : TX X→A)
    (U : AnalyticOnNhd ℝ u (I×ˢ S)) (V : AnalyticOnNhd ℝ v (I×ˢ S))
    (HA : AnalyticOnNhd ℝ H (I×ˢ S)) (FA : ∀ x∈S,AnalyticAt ℝ F (state u (0,x)))
    (Eu : Set.EqOn (timeDeriv u) (F ∘ state u) (I×ˢ S))
    (Ev : Set.EqOn (timeDeriv v) (fun q=>F (state v q)+quadraticNormalDrive H q) (I×ˢ S))
    (C : ∀ x∈S,u (0,x)=v (0,x)) :
    (∀ n≤2,∀ x∈S,jet eₜ n v (0,x)=jet eₜ n u (0,x)) ∧
    ∀ x∈S,jet eₜ 3 v (0,x)=jet eₜ 3 u (0,x)+H (0,x) := by
  have Step (n : ℕ) (J : ∀ k≤n,∀ x∈S,jet eₜ k v (0,x)=jet eₜ k u (0,x)) (x : X) (hx : x∈S) :
      jet eₜ (n+1) v (0,x)=jet eₜ (n+1) u (0,x)+jet eₜ n (quadraticNormalDrive H) (0,x) := by
    have W : ((0:ℝ),x)∈I×ˢ S := ⟨I₀,hx⟩
    have UA:=U _ W
    have VA:=V _ W
    have Q (k : ℕ) (hk : k≤n) : jet eₜ k (state u) (0,x)=jet eₜ k (state v) (0,x) := by
      have K : (fun y=>jet eₜ k u (0,y))=ᶠ[𝓝 x]fun y=>jet eₜ k v (0,y) :=
        mem_of_superset (SO.mem_nhds hx) (fun y hy=>(J k hk y hy).symm)
      apply state_jets k UA VA (J k hk x hx).symm
      rw [jet_space_cut k UA,jet_space_cut k VA,K.fderiv_eq]
    have Eq := jet_comp_congr eₜ n (FA x hx).contDiffAt (state_analytic UA).contDiffAt (state_analytic VA).contDiffAt Q
    have eN : I×ˢ S∈𝓝 ((0:ℝ),x) := (IO.prod SO).mem_nhds W
    have eU : timeDeriv u=ᶠ[𝓝 ((0:ℝ),x)] F ∘ state u := mem_of_superset eN Eu
    have eV : timeDeriv v=ᶠ[𝓝 ((0:ℝ),x)] fun q=>F (state v q)+quadraticNormalDrive H q :=
      mem_of_superset eN Ev
    have UA' := congrArg (fun M : TX X [×n]→L[ℝ]A=>M (fun _=>eₜ))
      ((eU.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds)
    have VA' := congrArg (fun M : TX X [×n]→L[ℝ]A=>M (fun _=>eₜ))
      ((eV.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds)
    change jet eₜ n (timeDeriv u) (0,x)=jet eₜ n (F ∘ state u) (0,x) at UA'
    change jet eₜ n (timeDeriv v) (0,x)=jet eₜ n (fun q=>(F ∘ state v) q+quadraticNormalDrive H q) (0,x) at VA'
    rw [show jet eₜ n (timeDeriv u) (0,x)=jet eₜ (n+1) u (0,x) from jet_fderiv_time _ _ UA.contDiffAt] at UA'
    rw [show jet eₜ n (timeDeriv v) (0,x)=jet eₜ (n+1) v (0,x) from jet_fderiv_time _ _ VA.contDiffAt] at VA'
    have E0 : state u (0,x)=state v (0,x):=Q 0 (by omega)
    have Fv : AnalyticAt ℝ (F ∘ state v) (0,x) := ((E0 ▸ FA x hx).comp (state_analytic VA))
    have HA₀ : AnalyticAt ℝ (quadraticNormalDrive H) (0,x) :=
      (((analyticAt_fst : AnalyticAt ℝ Prod.fst ((0:ℝ),x)).pow 2).div_const (c:=2)).smul (HA _ W)
    have Z := jet_add_actual n Fv.contDiffAt HA₀.contDiffAt
    rw [VA',Z,←Eq,←UA']
  have J : ∀ n≤2,∀ x∈S,jet eₜ n v (0,x)=jet eₜ n u (0,x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind m IH =>
      intro hm x hx
      cases m with
      | zero => exact (C x hx).symm
      | succ n =>
        have E := Step n (fun k hk y hy=>IH k (by omega) (by omega) y hy) x hx
        have z := quadratic_drive_jets I IO I₀ x H (fun t ht=>HA _ ⟨ht,hx⟩)
        rw [z.1 n (by omega),add_zero] at E
        exact E
  refine ⟨J,?_⟩
  intro x hx
  have E := Step 2 J x hx
  have z := quadratic_drive_jets I IO I₀ x H (fun t ht=>HA _ ⟨ht,hx⟩)
  rw [z.2] at E
  exact E

#print axioms quadratic_drive_jets
#print axioms actual_quadratic_drive_third_normal_jet
end
end SAQG.AnalyticCK
