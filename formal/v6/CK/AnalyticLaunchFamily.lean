import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
/-! A jointly analytic exact launch selector: regular completed
velocity rows on an already constructed analytic slice produce the
next analytic initial velocity, including nonconstant target rows.
The selector is unique at the chosen local branch. -/
namespace SAQG.AnalyticCK
open Filter Set ContinuousLinearMap
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000
variable {P E Q : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]

def analyticLaunchBlock (L : P→L[ℝ]Q) (B : E≃L[ℝ]Q) : (P×E)≃L[ℝ](P×Q) where
  toLinearEquiv :=
    { toFun := fun z=>(z.1,L z.1+B z.2)
      invFun := fun z=>(z.1,B.symm (z.2-L z.1))
      left_inv := fun z=>by simp
      right_inv := fun z=>by simp
      map_add' := fun x y=>by simp [Prod.add_def,add_assoc,add_left_comm,add_comm]
      map_smul' := fun t x=>by simp [Prod.smul_def,smul_add] }
  continuous_toFun := continuous_fst.prodMk ((L.continuous.comp continuous_fst).add (B.continuous.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk (B.symm.continuous.comp (continuous_snd.sub (L.continuous.comp continuous_fst)))

theorem actual_analytic_launch_family
    (F : P×E→Q) (r : P→Q) (p : P) (v : E) (B : E≃L[ℝ]Q)
    (HF : AnalyticAt ℝ F (p,v)) (Hr : AnalyticAt ℝ r p)
    (C : F (p,v)=r p)
    (G : (fderiv ℝ F (p,v)).comp (ContinuousLinearMap.inr ℝ P E)=B.toContinuousLinearMap) :
    ∃ V : P→E,AnalyticAt ℝ V p ∧ V p=v ∧
      (∀ᶠ x in 𝓝 p,F (x,V x)=r x) ∧
      ∀ W : P→E,ContinuousAt W p→W p=v→(∀ᶠ x in 𝓝 p,F (x,W x)=r x)→V=ᶠ[𝓝 p]W := by
  let T : P×E→P×Q := fun z=>(z.1,F z)
  let K : P→P×Q := fun x=>(x,r x)
  let L := (fderiv ℝ F (p,v)).comp (ContinuousLinearMap.inl ℝ P E)
  let J := analyticLaunchBlock L B
  have Tana : AnalyticAt ℝ T (p,v) := analyticAt_fst.prod HF
  have Kana : AnalyticAt ℝ K p := analyticAt_id.prod Hr
  have TK : T (p,v)=K p := Prod.ext rfl C
  have Deriv : fderiv ℝ T (p,v)=J.toContinuousLinearMap := by
    have D := ((ContinuousLinearMap.fst ℝ P E).hasFDerivAt.prodMk HF.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℝ T (p,v)=_ at D
    rw [D]
    apply ContinuousLinearMap.ext;intro z
    apply Prod.ext
    · rfl
    · have Z : (fderiv ℝ F (p,v)) z=
          (fderiv ℝ F (p,v)) (z.1,0)+(fderiv ℝ F (p,v)) (0,z.2) := by
        rw [←map_add];congr 1;simp
      have S := congrArg (fun M : E→L[ℝ]Q=>M z.2) G
      exact Z.trans (congrArg (fun y=>(fderiv ℝ F (p,v)) (z.1,0)+y) S)
  have TJ : HasStrictFDerivAt T J.toContinuousLinearMap (p,v) := Deriv ▸ Tana.hasStrictFDerivAt
  let inv := TJ.localInverse T J (p,v)
  let O := TJ.toOpenPartialHomeomorph T
  have Oana : AnalyticAt ℝ inv (T (p,v)) := by
    change AnalyticAt ℝ O.symm (O (p,v))
    apply O.analyticAt_symm' TJ.mem_toOpenPartialHomeomorph_source
    · exact Tana
    · exact Deriv
  have Inv₀ : inv (K p)=(p,v) := TK ▸ TJ.localInverse_apply_image
  let V:=fun x=>(inv (K x)).2
  have Vana : AnalyticAt ℝ V p :=
    ((ContinuousLinearMap.snd ℝ P E).analyticAt _).comp ((TK ▸ Oana).comp Kana)
  have Ir : ∀ᶠ x in 𝓝 p,T (inv (K x))=K x := by
    have H : Tendsto K (𝓝 p) (𝓝 (T (p,v))) := TK.symm ▸ Kana.continuousAt.tendsto
    exact H.eventually TJ.eventually_right_inverse
  have Pair : ∀ᶠ x in 𝓝 p,inv (K x)=(x,V x) := Ir.mono fun x h=>Prod.ext (congrArg (fun z : P×Q=>z.1) h) rfl
  refine ⟨V,Vana,congrArg Prod.snd Inv₀,?_,?_⟩
  · filter_upwards [Ir,Pair] with x e q
    rw [q] at e
    exact congrArg Prod.snd e
  · intro W hW hWV Wrow
    have CW : Tendsto (fun x=>(x,W x)) (𝓝 p) (𝓝 (p,v)) := by
      simpa only [id_eq,hWV] using (continuousAt_id.prodMk hW).tendsto
    have E : ∀ᶠ x in 𝓝 p,inv (T (x,W x))=(x,W x) := CW.eventually TJ.eventually_left_inverse
    filter_upwards [Wrow,E] with x e j
    have Y : T (x,W x)=K x := Prod.ext rfl e
    rw [Y] at j
    exact congrArg Prod.snd j

#print axioms actual_analytic_launch_family
end
end SAQG.AnalyticCK
