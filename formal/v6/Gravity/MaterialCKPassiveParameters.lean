import CK.ActualSecondOrderExistence
/-! §9, 2725–2813: the preparation amplitudes are passive transverse
coordinates of the genuine analytic CK problem. No independence of the
solution from the amplitudes is asserted. Only their derivative
columns are unused by the physical right hand side. -/
namespace SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.AnalyticCK Filter ContinuousLinearMap
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

variable {P K E I : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

def passiveDir (u : I → P) (i : I) : P × K := (u i, 0)

def fixedParameterLinear : TX P →L[ℝ] TX (P × K) :=
  (ContinuousLinearMap.fst ℝ ℝ P).prod
    ((ContinuousLinearMap.inl ℝ P K).comp (ContinuousLinearMap.snd ℝ ℝ P))

def fixedParameter (k : K) (q : TX P) : TX (P × K) := (q.1, q.2, k)

def parameterFibre (X : TX (P × K) → E) (k : K) : TX P → E :=
  X ∘ fixedParameter k

def passiveOriginalPoint (q : TX (P × K)) : TX P := (q.1, q.2.1)

def passiveRhs (F : K → CKLowerRhs P E I) : CKLowerRhs (P × K) E I :=
  fun q x v w h m => F q.2.2 (passiveOriginalPoint q) x v w h m

/-- Only old columns are read by the enlarged true first-order system.
An arbitrary change to the parameter derivative columns leaves it
literally unchanged, even if the physical solution varies with k. -/
theorem passive_system_ignores_parameter_columns (u : I → P) (F : K → CKLowerRhs P E I)
    (q : TX (P × K)) (w : Ext E I) (J J' : P × K →L[ℝ] Ext E I)
    (h : ∀ v : P, J (v, 0) = J' (v, 0)) :
    sysRhs (passiveDir (K:=K) u) (passiveRhs F) (q,w,J) =
      sysRhs (passiveDir (K:=K) u) (passiveRhs F) (q,w,J') := by
  have e (i : I) : J (passiveDir u i) = J' (passiveDir u i) := h (u i)
  simp [sysRhs, readArgs, e]

theorem fixed_parameter_hasFDerivAt (k : K) (q : TX P) :
    HasFDerivAt (fixedParameter k) (fixedParameterLinear (K:=K)) q := by
  have h := (fixedParameterLinear (P:=P) (K:=K)).hasFDerivAt (x:=q).add_const (0,0,k)
  have eq : (fun p : TX P => fixedParameterLinear p + (0,0,k)) = fixedParameter k := by
    funext p
    change (p.1,p.2,(0:K)) + (0,0,k) = (p.1,p.2,k)
    simp
  rwa [eq] at h

theorem fixed_parameter_analytic (k : K) (q : TX P) :
    AnalyticAt ℝ (fixedParameter k) q := by
  change AnalyticAt ℝ (fun p : TX P => (p.1, p.2, k)) q
  exact analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)

theorem parameter_fibre_partial {X : TX (P × K) → E} {q : TX P} (k : K) (a : TX P)
    (hX : DifferentiableAt ℝ X (fixedParameter k q)) :
    readPartial (parameterFibre X k) a q =
      readPartial X (fixedParameterLinear a) (fixedParameter k q) := by
  unfold parameterFibre readPartial
  rw [(hX.hasFDerivAt.comp q (fixed_parameter_hasFDerivAt k q)).fderiv]
  rfl

theorem parameter_fibre_second_partial [CompleteSpace E] {X : TX (P × K) → E} {q : TX P}
    (k : K) (a b : TX P) (hX : AnalyticAt ℝ X (fixedParameter k q)) :
    readPartial (readPartial (parameterFibre X k) a) b q =
      readPartial (readPartial X (fixedParameterLinear a)) (fixedParameterLinear b)
        (fixedParameter k q) := by
  have H : readPartial (parameterFibre X k) a =ᶠ[𝓝 q]
      parameterFibre (readPartial X (fixedParameterLinear a)) k := by
    filter_upwards [(fixed_parameter_analytic k q).continuousAt.tendsto.eventually hX.eventually_analyticAt]
      with p hp
    exact parameter_fibre_partial k a hp.differentiableAt
  have h := H.fderiv_eq (𝕜:=ℝ)
  exact (congrArg (fun d : TX P →L[ℝ] E => d b) h).trans
    (parameter_fibre_partial k b (original_ck_partial_analytic hX _).differentiableAt)

omit [Fintype I] in
theorem parameter_fibre_satisfies_literal_second_order [CompleteSpace E]
    (u : I → P) (F : K → CKLowerRhs P E I) {X : TX (P × K) → E} {q : TX P} (k : K)
    (hX : AnalyticAt ℝ X (fixedParameter k q)) :
    CKSecondOrderAt u (F k) (parameterFibre X k) q ↔
      CKSecondOrderAt (passiveDir u) (passiveRhs F) X (fixedParameter k q) := by
  have he : fixedParameterLinear (K:=K) (evolutionAxis (P:=P)) = evolutionAxis := rfl
  have hs (i : I) : fixedParameterLinear (K:=K) (transverseAxis (u i)) =
      transverseAxis (passiveDir u i) := rfl
  unfold CKSecondOrderAt
  simp only [parameter_fibre_second_partial _ _ _ hX,
    parameter_fibre_partial _ _ hX.differentiableAt, he, hs]
  rfl

section Existence
variable [CompleteSpace P] [CompleteSpace K] [CompleteSpace E]
  [Nontrivial (P × K)] [FiniteDimensional ℝ (P × K)]
  [FiniteDimensional ℝ (ClockState (P × K) (Ext E I))]

/-- Jointly analytic initial data give one jointly analytic history,
not a separately chosen family of solutions. Both physical Cauchy
traces and the literal PDE hold after freezing a nearby parameter. -/
theorem original_passive_parameter_CK_germ (u : I → P) (F : K → CKLowerRhs P E I)
    (a b : P × K → E) (x : P) (k : K)
    (Ha : AnalyticAt ℝ a (x,k)) (Hb : AnalyticAt ℝ b (x,k))
    (HF : AnalyticAt ℝ (flatRhs (passiveRhs F))
      (readArgs (passiveDir u)
        ((0,(x,k)),materialInitialExt (passiveDir u) a b (x,k),
          fderiv ℝ (materialInitialExt (passiveDir u) a b) (x,k)))) :
    ∃ X : TX (P × K) → E, AnalyticAt ℝ X (0,(x,k)) ∧
      (∀ᶠ p in 𝓝 (x,k), parameterFibre X p.2 (0,p.1) = a p ∧
        readPartial (parameterFibre X p.2) evolutionAxis (0,p.1) = b p) ∧
      ∀ᶠ p in 𝓝 ((0:ℝ),(x,k)),
        AnalyticAt ℝ (parameterFibre X p.2.2) (passiveOriginalPoint p) ∧
        CKSecondOrderAt u (F p.2.2) (parameterFibre X p.2.2) (passiveOriginalPoint p) := by
  obtain ⟨X, AX, TA, TB, _, EQ⟩ :=
    actual_material_second_order_CK_local_existence (passiveDir u) (passiveRhs F) a b (x,k) Ha Hb HF
  refine ⟨X, AX, ?_, ?_⟩
  · let c : P × K →L[ℝ] TX (P × K) := ContinuousLinearMap.inr ℝ ℝ (P × K)
    filter_upwards [TA, TB, c.continuous.continuousAt.tendsto.eventually AX.eventually_analyticAt]
      with p a₀ b₀ h
    exact ⟨a₀, (parameter_fibre_partial p.2 evolutionAxis h.differentiableAt).trans b₀⟩
  · filter_upwards [AX.eventually_analyticAt, EQ] with p ha h
    exact ⟨ha.comp (fixed_parameter_analytic p.2.2 (passiveOriginalPoint p)),
      (parameter_fibre_satisfies_literal_second_order u F p.2.2 ha).mpr h.1⟩

end Existence

#print axioms passive_system_ignores_parameter_columns
#print axioms fixed_parameter_analytic
#print axioms parameter_fibre_partial
#print axioms parameter_fibre_second_partial
#print axioms parameter_fibre_satisfies_literal_second_order
#print axioms original_passive_parameter_CK_germ
end
end SAQG.Sections.Gravity.MaterialCKFirstOrder
