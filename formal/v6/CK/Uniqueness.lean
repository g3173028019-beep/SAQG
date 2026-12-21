import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic
/-! Analytic uniqueness of the resolved noncharacteristic first-order
system. No existence of analytic solutions is assumed or asserted. -/
namespace SAQG.AnalyticCK
open Set Filter ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
def jet (d : E) (n : ℕ) (u : E → A) (z : E) : A :=
  iteratedFDeriv ℝ n u z (fun _ => d)

@[simp] theorem jet_zero (d : E) (u : E → A) (z : E) : jet d 0 u z=u z := rfl

theorem jet_prod (d : E) (n : ℕ) {u : E → A} {v : E → B} {z : E}
    (U : ContDiffAt ℝ n u z) (V : ContDiffAt ℝ n v z) :
    jet d n (fun p => (u p,v p)) z=(jet d n u z,jet d n v z) := by
  unfold jet
  rw [iteratedFDeriv_prodMk U V le_rfl];rfl

/-- Equality of the first n directional jets propagates through a common
nonlinear right-hand side. Every Taylor partition sees only these jets. -/
theorem jet_comp_congr (d : E) (n : ℕ) {u v : E → A} {z : E} {g : A → B}
    (G : ContDiffAt ℝ n g (u z)) (U : ContDiffAt ℝ n u z) (V : ContDiffAt ℝ n v z)
    (H : ∀ k ≤ n,jet d k u z=jet d k v z) :
    jet d n (g ∘ u) z=jet d n (g ∘ v) z := by
  have h₀ : u z=v z:=H 0 (Nat.zero_le n)
  unfold jet
  rw [iteratedFDeriv_comp G U le_rfl,iteratedFDeriv_comp (h₀ ▸ G) V le_rfl,h₀]
  simp only [FormalMultilinearSeries.taylorComp, _root_.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  apply Finset.sum_congr rfl;intro c _
  congr 1;funext i
  exact H _ (c.partSize_le i)

/-- fderiv applied to fixed direction, reordered to the last slot, and
then to the first slot by analytic symmetry of the full derivative. -/
theorem jet_dir (d e : E) (n : ℕ) {u : E → A} {z : E}
    (D : ContDiffAt ℝ ω u z) :
    jet d n (fun y => fderiv ℝ u y e) z=fderiv ℝ (jet d n u) z e := by
  have U : ContDiffAt ℝ n (fderiv ℝ u) z := D.fderiv_right (m:=n) (by simp)
  have Df : DifferentiableAt ℝ (iteratedFDeriv ℝ n u) z :=
    D.differentiableAt_iteratedFDeriv (by simp)
  let ve : Fin n → E:=fun _=>d
  change iteratedFDeriv ℝ n ((ContinuousLinearMap.apply ℝ A e) ∘ fderiv ℝ u) z ve=_
  rw [(ContinuousLinearMap.apply ℝ A e).iteratedFDeriv_comp_left U le_rfl]
  change iteratedFDeriv ℝ n (fderiv ℝ u) z ve e=_
  have R:=iteratedFDeriv_succ_apply_right (𝕜:=ℝ) (f:=u) (x:=z) (Fin.snoc ve e)
  simp only [Fin.init_snoc,Fin.snoc_last] at R
  rw [←R,Fin.snoc_eq_cons_rotate]
  change iteratedFDeriv ℝ (n+1) u z (Fin.cons e ve ∘ finRotate (n+1))=_
  rw [D.iteratedFDeriv_comp_perm, Df.iteratedFDeriv_succ_apply_left' (m:=Fin.cons e ve)]
  simp only [Fin.cons_zero,Fin.tail_cons,ve]
  rfl

theorem jet_fderiv_time (d : E) (n : ℕ) {u : E → A} {z : E}
    (D : ContDiffAt ℝ ω u z) :
    jet d n (fun y=>fderiv ℝ u y d) z=jet d (n+1) u z := by
  rw [jet_dir d d n D]
  have Df : DifferentiableAt ℝ (iteratedFDeriv ℝ n u) z :=
    D.differentiableAt_iteratedFDeriv (by simp)
  unfold jet
  rw [Df.iteratedFDeriv_succ_apply_left'];rfl

section System
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [CompleteSpace A]

abbrev TX (X : Type*) := ℝ×X
def eₜ : TX X := (1,0)
def spaceLinear : ((TX X) →L[ℝ] A) →L[ℝ] (X→L[ℝ] A) :=
  (ContinuousLinearMap.compL ℝ X (TX X) A).flip (ContinuousLinearMap.inr ℝ ℝ X)
def spaceDeriv (u : TX X → A) (z : TX X) : X→L[ℝ] A := spaceLinear (fderiv ℝ u z)
def timeDeriv (u : TX X → A) (z : TX X) : A := fderiv ℝ u z eₜ
def state (u : TX X → A) (z : TX X) : (TX X) × A × (X→L[ℝ] A) := (z,u z,spaceDeriv u z)

theorem spaceDeriv_analytic {u : TX X→A} {z : TX X} (U : AnalyticAt ℝ u z) :
    AnalyticAt ℝ (spaceDeriv u) z :=
  (spaceLinear (X:=X) (A:=A)).analyticAt _ |>.comp U.fderiv

theorem state_analytic {u : TX X→A} {z : TX X} (U : AnalyticAt ℝ u z) :
    AnalyticAt ℝ (state u) z :=
  analyticAt_id.prod (U.prod (spaceDeriv_analytic U))

theorem jet_space (n : ℕ) {u : TX X→A} {z : TX X} (U : AnalyticAt ℝ u z) (v : X) :
    jet eₜ n (spaceDeriv u) z v=spaceDeriv (jet eₜ n u) z v := by
  have E : ContDiffAt ℝ n (spaceDeriv u) z := (spaceDeriv_analytic U).contDiffAt
  let ev: (X→L[ℝ] A)→L[ℝ] A:=ContinuousLinearMap.apply ℝ A v
  have J := ev.iteratedFDeriv_comp_left E (i:=n) le_rfl
  have K := congrArg (fun M : (TX X) [×n]→L[ℝ] A=>M (fun _=>eₜ)) J
  change jet eₜ n (fun z=>fderiv ℝ u z (0,v)) z=jet eₜ n (spaceDeriv u) z v at K
  rw [←K,jet_dir _ _ _ U.contDiffAt]
  rfl

theorem jet_space_cut (n : ℕ) {u : TX X→A} {x : X} (U : AnalyticAt ℝ u (0,x)) :
    jet eₜ n (spaceDeriv u) (0,x)=fderiv ℝ (fun w=>jet eₜ n u (0,w)) x := by
  ext v
  rw [jet_space n U v]
  have Df : DifferentiableAt ℝ (iteratedFDeriv ℝ n u) (0,x) :=
    (U.contDiffAt (n:=ω)).differentiableAt_iteratedFDeriv (by simp)
  have Dj : DifferentiableAt ℝ (jet eₜ n u) (0,x) := by
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n=>TX X) A (fun _=>eₜ)).differentiableAt.comp _ Df
  let i : X→L[ℝ]TX X:=ContinuousLinearMap.inr ℝ ℝ X
  have Q := (Dj.hasFDerivAt.comp x i.hasFDerivAt).fderiv
  change fderiv ℝ (fun w=>jet eₜ n u (0,w)) x = _ at Q
  rw [Q];rfl

theorem state_jets (n : ℕ) {u v : TX X→A} {z : TX X} (U : AnalyticAt ℝ u z) (V : AnalyticAt ℝ v z)
    (H : jet eₜ n u z=jet eₜ n v z)
    (J : jet eₜ n (spaceDeriv u) z=jet eₜ n (spaceDeriv v) z) :
    jet eₜ n (state u) z=jet eₜ n (state v) z := by
  have n₁ : ContDiffAt ℝ n (fun z : TX X=> z) z := contDiffAt_id
  have n₂ : ContDiffAt ℝ n u z:=U.contDiffAt
  have n₃ : ContDiffAt ℝ n v z:=V.contDiffAt
  have n₄ : ContDiffAt ℝ n (spaceDeriv u) z:=(spaceDeriv_analytic U).contDiffAt
  have n₅ : ContDiffAt ℝ n (spaceDeriv v) z:=(spaceDeriv_analytic V).contDiffAt
  unfold state
  rw [jet_prod _ _ n₁ (n₂.prodMk n₄),jet_prod _ _ n₁ (n₃.prodMk n₅),jet_prod _ _ n₂ n₄,jet_prod _ _ n₃ n₅,H,J]

theorem analytic_cut_jet_unique (I : Set ℝ) (S : Set X) (I₀ : 0∈I) (IO : IsOpen I) (SO : IsOpen S)
    (F : TX X × A × (X→L[ℝ] A)→A) (u v : TX X→A)
    (U : AnalyticOnNhd ℝ u (I ×ˢ S)) (V : AnalyticOnNhd ℝ v (I ×ˢ S))
    (UF : ∀ x∈S,AnalyticAt ℝ F (state u (0,x)))
    (Eu : Set.EqOn (timeDeriv u) (F ∘ state u) (I ×ˢ S))
    (Ev : Set.EqOn (timeDeriv v) (F ∘ state v) (I ×ˢ S))
    (D : ∀ x∈S,u (0,x)=v (0,x)) :
    ∀ n : ℕ,∀ x∈S,jet eₜ n u (0,x)=jet eₜ n v (0,x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n IH =>
    cases n with
    | zero => exact D
    | succ n =>
      intro x X₀
      have W : (0,x)∈I ×ˢ S := ⟨I₀,X₀⟩
      have UV :=U (0,x) W
      have VV :=V (0,x) W
      have N : I ×ˢ S ∈ 𝓝 ((0:ℝ),x) := (IO.prod SO).mem_nhds W
      have Eu' : timeDeriv u =ᶠ[𝓝 ((0:ℝ),x)] F ∘ state u := mem_of_superset N Eu
      have Ev' : timeDeriv v =ᶠ[𝓝 ((0:ℝ),x)] F ∘ state v := mem_of_superset N Ev
      have Q (k : ℕ) (H : k≤n) : jet eₜ k (state u) (0,x)=jet eₜ k (state v) (0,x) := by
        have q (y : X) (Y : y∈S) := IH k (Nat.lt_succ_of_le H) y Y
        have J : (fun w=>jet eₜ k u (0,w)) =ᶠ[𝓝 x] (fun w=>jet eₜ k v (0,w)) :=
          mem_of_superset (SO.mem_nhds X₀) q
        apply state_jets k UV VV (q x X₀)
        rw [jet_space_cut k UV,jet_space_cut k VV,J.fderiv_eq]
      have G := jet_comp_congr eₜ n (UF x X₀).contDiffAt (state_analytic UV).contDiffAt (state_analytic VV).contDiffAt Q
      have u₁ : jet eₜ n (timeDeriv u) (0,x)=jet eₜ n (F ∘ state u) (0,x) :=
        congrArg (fun M : TX X [×n]→L[ℝ] A=>M fun _=>eₜ) ((Eu'.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds)
      have v₁ : jet eₜ n (timeDeriv v) (0,x)=jet eₜ n (F ∘ state v) (0,x) :=
        congrArg (fun M : TX X [×n]→L[ℝ] A=>M fun _=>eₜ) ((Ev'.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds)
      rw [show jet eₜ n (timeDeriv u) (0,x)=jet eₜ (n+1) u (0,x) from jet_fderiv_time _ _ UV.contDiffAt] at u₁
      rw [show jet eₜ n (timeDeriv v) (0,x)=jet eₜ (n+1) v (0,x) from jet_fderiv_time _ _ VV.contDiffAt] at v₁
      exact u₁.trans (G.trans v₁.symm)

/-- The scalar time reading at each fixed spatial point. -/
theorem iteratedDeriv_time_line (I : Set ℝ) (IO : IsOpen I) (x : X) (u : TX X→A)
    (U : ∀ t∈I,AnalyticAt ℝ u (t,x)) :
    ∀ n : ℕ, Set.EqOn (iteratedDeriv n (fun t=>u (t,x))) (fun t=>jet eₜ n u (t,x)) I := by
  intro n
  induction n with
  | zero => intro t _;rfl
  | succ n H =>
    intro t T
    have eq : iteratedDeriv n (fun t=>u (t,x)) =ᶠ[𝓝 t] (fun t=>jet eₜ n u (t,x)) :=
      mem_of_superset (IO.mem_nhds T) H
    rw [iteratedDeriv_succ, eq.deriv_eq]
    have D : ContDiffAt ℝ ω u (t,x):=(U t T).contDiffAt
    have Df : DifferentiableAt ℝ (iteratedFDeriv ℝ n u) (t,x) :=
      D.differentiableAt_iteratedFDeriv (by simp)
    have Dj : DifferentiableAt ℝ (jet eₜ n u) (t,x) := by
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n=>TX X) A (fun _=>eₜ)).differentiableAt.comp _ Df
    let i : ℝ→L[ℝ]TX X:=ContinuousLinearMap.inl ℝ ℝ X
    have P : HasFDerivAt (fun s : ℝ=>(s,x)) i t := hasFDerivAt_prodMk_left t x
    have Q := (Dj.hasFDerivAt.comp t P).hasDerivAt.deriv
    change deriv (fun s=>jet eₜ n u (s,x)) t=fderiv ℝ (jet eₜ n u) (t,x) eₜ at Q
    rw [Q]
    exact (jet_dir eₜ eₜ n D).symm.trans (jet_fderiv_time eₜ n D)

private theorem equal_germ_of_jets {u v : ℝ→A} (U : AnalyticAt ℝ u 0) (V : AnalyticAt ℝ v 0)
    (H : ∀ n : ℕ,iteratedDeriv n u 0=iteratedDeriv n v 0) : u =ᶠ[𝓝 0] v := by
  have D : AnalyticAt ℝ (fun t=>u t-v t) 0 := U.fun_sub V
  have J : analyticOrderAt (fun t=>u t-v t) 0 = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.mpr;intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero D).mpr
    intro k _
    rw [iteratedDeriv_fun_sub U.contDiffAt V.contDiffAt,H,sub_self]
  exact (analyticOrderAt_eq_top.mp J).mono (fun t E=>sub_eq_zero.mp E)

theorem analytic_ck_unique_on_cylinder (I : Set ℝ) (S : Set X) (I₀ : 0∈I)
    (IO : IsOpen I) (IC : IsPreconnected I) (SO : IsOpen S)
    (F : TX X × A × (X→L[ℝ] A)→A) (u v : TX X→A)
    (U : AnalyticOnNhd ℝ u (I ×ˢ S)) (V : AnalyticOnNhd ℝ v (I ×ˢ S))
    (UF : ∀ x∈S,AnalyticAt ℝ F (state u (0,x)))
    (Eu : Set.EqOn (timeDeriv u) (F ∘ state u) (I ×ˢ S))
    (Ev : Set.EqOn (timeDeriv v) (F ∘ state v) (I ×ˢ S))
    (D : ∀ x∈S,u (0,x)=v (0,x)) : Set.EqOn u v (I ×ˢ S) := by
  rintro ⟨t,x⟩ ⟨T,X₀⟩
  let i : ℝ→L[ℝ]TX X:=ContinuousLinearMap.inl ℝ ℝ X
  have P (r : ℝ) : AnalyticAt ℝ (fun s : ℝ=>(s,x)) r := analyticAt_id.prod analyticAt_const
  have A (w : TX X→A) (W : AnalyticOnNhd ℝ w (I ×ˢ S)) : AnalyticOnNhd ℝ (fun r=>w (r,x)) I :=
    fun r R=>AnalyticAt.comp (f:=fun s : ℝ=>(s,x)) (g:=w) (x:=r) (W (r,x) ⟨R,X₀⟩) (P r)
  have U₀ := A u U
  have V₀ := A v V
  have E := analytic_cut_jet_unique I S I₀ IO SO F u v U V UF Eu Ev D
  have germ := equal_germ_of_jets (U₀ 0 I₀) (V₀ 0 I₀) (fun n=>by
    rw [iteratedDeriv_time_line I IO x u (fun t T=>U _ ⟨T,X₀⟩) n I₀,
      iteratedDeriv_time_line I IO x v (fun t T=>V _ ⟨T,X₀⟩) n I₀]
    exact E n x X₀)
  exact U₀.eqOn_of_preconnected_of_eventuallyEq V₀ IC I₀ germ T

/-- Germ interface: same complete initial analytic germ implies uniqueness
at the noncharacteristic slice point, without global PDE assumptions. -/
theorem analytic_ck_unique_germ {x : X} (F : TX X × A × (X→L[ℝ] A)→A)
    (u v : TX X→A) (U : AnalyticAt ℝ u (0,x)) (V : AnalyticAt ℝ v (0,x))
    (UF : AnalyticAt ℝ F (state u (0,x)))
    (Eu : timeDeriv u =ᶠ[𝓝 ((0:ℝ),x)] F ∘ state u)
    (Ev : timeDeriv v =ᶠ[𝓝 ((0:ℝ),x)] F ∘ state v)
    (D : (fun y=>u (0,y)) =ᶠ[𝓝 x] (fun y=>v (0,y))) : u =ᶠ[𝓝 ((0:ℝ),x)] v := by
  have J : Tendsto (fun y : X=>state u (0,y)) (𝓝 x) (𝓝 (state u (0,x))) := by
    let i : X→L[ℝ]TX X:=ContinuousLinearMap.inr ℝ ℝ X
    exact (state_analytic U).continuousAt.tendsto.comp (i.continuous.continuousAt.tendsto)
  have E : ∀ᶠ z : TX X in 𝓝 ((0:ℝ),x), AnalyticAt ℝ u z ∧ AnalyticAt ℝ v z ∧
      timeDeriv u z=F (state u z) ∧ timeDeriv v z=F (state v z) :=
    U.eventually_analyticAt.and (V.eventually_analyticAt.and (Eu.and Ev))
  obtain ⟨I,S,IO,I₀,SO,X₀,P⟩:=mem_nhds_prod_iff'.mp E
  obtain ⟨r,R,H⟩:=Metric.mem_nhds_iff.mp (IO.mem_nhds I₀)
  have Q : ∀ᶠ y : X in 𝓝 x,y∈S ∧ AnalyticAt ℝ F (state u (0,y)) ∧ u (0,y)=v (0,y) :=
    (show ∀ᶠ y : X in 𝓝 x, y∈S from SO.mem_nhds X₀).and ((J.eventually UF.eventually_analyticAt).and D)
  obtain ⟨S',HS',SO',XS'⟩:=eventually_nhds_iff.mp Q
  let I':=Metric.ball (0:ℝ) r
  have I₀' : 0∈I' := Metric.mem_ball_self R
  have IO' : IsOpen I' := Metric.isOpen_ball
  have IC : IsPreconnected I' := (convex_ball (0:ℝ) r).isPreconnected
  have X : I' ×ˢ S' ⊆ {z | AnalyticAt ℝ u z ∧ AnalyticAt ℝ v z ∧
      timeDeriv u z=F (state u z) ∧ timeDeriv v z=F (state v z)} :=
    fun p M=>P ⟨H M.1,(HS' p.2 M.2).1⟩
  have eq := analytic_ck_unique_on_cylinder I' S' I₀' IO' IC SO' F u v
    (fun p S=>(X S).1) (fun p S=>(X S).2.1) (fun y M=>(HS' y M).2.1)
    (fun p S=>(X S).2.2.1) (fun p S=>(X S).2.2.2) (fun y M=>(HS' y M).2.2)
  exact mem_of_superset ((IO'.prod SO').mem_nhds ⟨I₀',XS'⟩) eq

#print axioms jet_comp_congr
#print axioms jet_dir
#print axioms jet_space_cut
#print axioms analytic_cut_jet_unique
#print axioms analytic_ck_unique_on_cylinder
#print axioms analytic_ck_unique_germ
end System
end
end SAQG.AnalyticCK
