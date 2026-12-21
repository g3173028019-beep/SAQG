import Gravity.Section08HingeScaleReadback
import Gravity.Section08ActualFrozenAffine
import Gravity.Section08ActualNormalizedAreaJets

/-! Third jets of the original signed geodesic hinge defect. A single
compact control family supplies the mixed fifth derivative; only
individually registered physical wedges are summed. The frozen value
and affine coefficient cancel for every actual time, before taking
time derivatives. -/
open Filter Set MeasureTheory
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar GeodesicScaleTaylor GeodesicRescaled
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

def commonActualWedgeGram (U : UniformChart (ℝ×(P×ℝ)) Coord)
    (z : ℝ×(CommonWedgeControls P×ℝ)) : WedgeGram :=
  z.2.1.2 (commonWedgeLengths U z.1 z.2.1 z.2.2)

omit [CompleteSpace P] in
theorem commonActualWedgeGram_C5 (U : UniformChart (ℝ×(P×ℝ)) Coord)
    (h : ContDiff ℝ 5 U.normalizedEnergy) : ContDiff ℝ 5 (commonActualWedgeGram U) := by
  have pr : ContDiff ℝ 5 (fun z : ℝ×(CommonWedgeControls P×ℝ)=>z.2.1.2) :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_snd)
  apply pr.clm_apply
  refine contDiff_pi.2 (fun j=>contDiff_pi.2 (fun k=>?_))
  have L : ContDiff ℝ 5 (fun z : ℝ×(CommonWedgeControls P×ℝ)=>z.2.1.1 j k) :=
    (contDiff_apply ℝ (fun _ : Vtx=>P) k).comp
      ((contDiff_apply ℝ (fun _ : Vtx=>Vtx→P) j).comp
        (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)))
  exact h.comp (contDiff_fst.prodMk (L.prodMk (contDiff_snd.comp contDiff_snd)))

omit [CompleteSpace P] in
theorem commonActualWedgeLength_C5 (U : UniformChart (ℝ×(P×ℝ)) Coord)
    (h : ContDiff ℝ 5 U.normalizedEnergy) (q : CommonWedgeControls P) (t : ℝ) :
    ContDiff ℝ 5 (fun a : ℝ=>commonWedgeLengths U a q t) :=
  contDiff_pi.2 (fun _j=>contDiff_pi.2 (fun _k=>h.comp (contDiff_id.prodMk contDiff_const)))

/-- Main finite circuit estimate. Its registration records a common
strict physical signed Gram family, the actual physical geodesic
readback at a_h, and the genuine zero/affine first jets at the rescaled
anchor. The latter can be filled by
`original_actual_hinge_circuit_zero_and_affine_scale_jet`, not by
assuming an angle estimate. -/
theorem original_actual_uniform_third_hinge_angle_jets
    (U : UniformChart (ℝ×(P×ℝ)) Coord) (G : PhysicalGeodesicHistory R)
    (m : ∀ n (h : H n),Fin ((R.registry n).walk h).length→CommonWedgeControls P)
    (anchor : ∀ n,H n→Coord) (K : Set (CommonWedgeControls P)) (hK : IsCompact K)
    (A T₀ r : ℝ) (hA : 0<A) (time : r<T₀) (N : ℕ)
    (star : ∀ n h,((R.registry n).walk h).length≤N)
    (marks : ∀ n h i,m n h i∈K)
    (scale : ∀ n h,(R.registry n).localHingeScale h≤A)
    (linearMap : ∀ n h i, let D := R.registry n; let X := D.indexedIncidence h
      (m n h i).2=normalizedPhysicalGram (X i).after (D.localHingeScale h)
       (normalizedWedgeFrame (physicalAnchor D.A (D.ref h)) (D.localHingeScale h)
        (X i).ray (X (finRotate _ i)).ray))
    (so : ContDiff ℝ 5 U.scale) (ori : ContDiff ℝ 5 U.origin)
    (dir : ContDiff ℝ 5 U.direction) (conn : ContDiff ℝ 5 U.Γ) (met : ContDiff ℝ 5 U.g)
    (strict : ∀ a∈Icc (-A) A,∀ q∈K,∀ t∈Icc (-T₀) T₀,
      commonActualWedgeGram U (a,(q,t))∈wedgeStrict)
    (readback : ∀ n h t, commonHingeCircuit U G m n h ((R.registry n).localHingeScale h) t=
      G.taylorActualLengths n h t)
    (initial : ∀ n h t,t∈Ioo (-T₀) T₀ →
      commonHingeCircuit U G m n h 0 t=G.taylorFrozenLengths n h t (anchor n h) ∧
       HasDerivAt (fun a=>commonHingeCircuit U G m n h a t)
        (((R.registry n).localHingeScale h)⁻¹ • G.taylorAffineTerm n h t (anchor n h)) 0)
    (hg : ∀ n h t,t∈Ioo (-T₀) T₀ →DifferentiableAt ℝ (fun x=>G.g (t,x)) (anchor n h))
    (hDet : ∀ n h t,t∈Ioo (-T₀) T₀ →(frozenCovectorMatrix (G.g (t,anchor n h))).det≠0)
    (frozen : ∀ n h t,t∈Ioo (-T₀) T₀ →PhysicalFrozenTaylorAdmissible G n h t (anchor n h)) :
    ∃ B≥0,∀ n h t,|t|≤r→∀ j≤(3:ℕ),
      |iteratedDeriv j (G.hingeDefect n h) t|≤B*((R.registry n).localHingeScale h)^2 := by
  let W := CommonWedgeControls P
  let Θ := commonActualWedgeGram U
  have U5 := U.normalizedEnergy_C5 so ori dir conn met
  have Θ5 : ContDiff ℝ 5 Θ := commonActualWedgeGram_C5 U U5
  let Bx := Icc (-A) A ×ˢ (K ×ˢ Icc (-T₀) T₀)
  have CBx : IsCompact Bx := isCompact_Icc.prod (hK.prod isCompact_Icc)
  have Kθ := CBx.image Θ5.continuous
  have Hθ : Θ '' Bx⊆wedgeStrict := by
    rintro _ ⟨⟨a,q,t⟩,⟨ha,hq,ht⟩,rfl⟩
    exact strict a ha q hq t ht
  have EXT (pos : Bool) : ∃ O : Set WedgeGram, IsOpen O ∧ Θ '' Bx⊆O ∧
      ∃ f : WedgeGram→ℝ,ContDiff ℝ 5 f ∧ EqOn f (wedgeUniversal pos) O :=
    common_compact_strict_extension _ _ _ isOpen_wedgeStrict Kθ Hθ 5
      (wedgeUniversal_contDiffOn pos 5)
  choose O hO Oθ w w5 weq using EXT
  let F (pos : Bool) := w pos ∘ Θ
  have f5 (pos : Bool) : ContDiff ℝ 5 (F pos) := (w5 pos).comp Θ5
  have est (pos : Bool) (j : ℕ) (hj : j≤3) :=
    common_compact_affine_scale_time_jets (F pos) (f5 pos) K hK A T₀ hA.le j hj
  choose b hb H using est
  let C (j : Fin 4) := max (b false j (Nat.le_of_lt_succ j.isLt)) (b true j (Nat.le_of_lt_succ j.isLt))
  let C₀ := ∑ j : Fin 4,C j
  have hC (j : Fin 4) : 0≤C j := (hb false j _).trans (le_max_left _ _)
  have hC₀ : 0≤C₀ := Finset.sum_nonneg (fun j _=>hC j)
  have bi (pos : Bool) (j : ℕ) (hj : j≤3) : b pos j hj≤C₀ := by
    let k : Fin 4 := ⟨j,Nat.lt_succ_of_le hj⟩
    have hCk : C k≤C₀ := Finset.single_le_sum (f:=C) (fun l _=>hC l) (Finset.mem_univ k)
    cases pos
    · exact (le_max_left _ _).trans hCk
    · exact (le_max_right _ _).trans hCk
  refine ⟨(N:ℝ)*C₀,by positivity,?_⟩
  intro n h t ht j hj
  let D := R.registry n
  let X := D.indexedIncidence h
  let a := D.localHingeScale h
  let c := anchor n h
  let I := Fin (D.walk h).length
  let q : I→W := m n h
  let Cct := G.taylorCircuit n h
  let L := commonHingeCircuit U G m n h
  let f (i : I) (s u : ℝ) := F (G.pos n h i) (s,(q i,u))
  have ha : 0<a := D.localHingeScale_pos h
  have haI : a∈Icc (-A) A := ⟨(neg_nonpos.mpr hA.le).trans ha.le,scale n h⟩
  have htO : t∈Ioo (-T₀) T₀ := by
    have E := abs_le.mp ht
    constructor <;> linarith only [E.1,E.2,time]
  have T0I (u : ℝ) (hu : u∈Ioo (-T₀) T₀) : u∈Icc (-T₀) T₀ := Ioo_subset_Icc_self hu
  have Ls (s u : ℝ) (hs : s∈Icc (-A) A) (hu : u∈Icc (-T₀) T₀) :
      (∑ i : I,f i s u)=Cct (L s u) := by
    unfold Cct PhysicalGeodesicHistory.taylorCircuit
    rw [actualNormalizedLengthDefect_eq_universal_sum _ _ _ _ ha.ne']
    apply Finset.sum_congr rfl
    intro i _
    have mem : (s,(q i,u))∈Bx:=⟨hs,marks n h i,hu⟩
    change w (G.pos n h i) (Θ (s,(q i,u)))=
      wedgeUniversal (G.pos n h i) (actualCircuitWedgeGramMap X (finRotate _) a i (L s u))
    rw [weq _ (Oθ _ (mem_image_of_mem Θ mem))]
    congr 1
    unfold Θ commonActualWedgeGram actualCircuitWedgeGramMap
    change (q i).2 (commonWedgeLengths U s (q i) u)=_
    rw [show (q i).2=_ from linearMap n h i]
    rfl
  have Act : (fun u=>∑ i : I,f i a u)=ᶠ[𝓝 t] G.hingeDefect n h := by
    filter_upwards [isOpen_Ioo.mem_nhds htO] with u hu
    rw [Ls a u haI (T0I u hu),show L a u=G.taylorActualLengths n h u from readback n h u]
    exact G.taylorCircuit_actual n h u
  have hzI : (0:ℝ)∈Icc (-A) A := ⟨neg_nonpos.mpr hA.le,hA.le⟩
  have Zero : (fun u=>∑ i : I,f i 0 u)=ᶠ[𝓝 t] (fun _=>0) := by
    filter_upwards [isOpen_Ioo.mem_nhds htO] with u hu
    rw [Ls 0 u hzI (T0I u hu),show L 0 u=G.taylorFrozenLengths n h u c from (initial n h u hu).1]
    exact G.taylorFrozen_defect_zero n h u c (frozen n h u hu)
  have Hscale (i : I) (u : ℝ) : ContDiff ℝ 5 (fun s=>f i s u) :=
    (f5 (G.pos n h i)).comp (contDiff_id.prodMk contDiff_const)
  have First : (fun u=>∑ i : I,deriv (fun s=>f i s u) 0)=ᶠ[𝓝 t] (fun _=>0) := by
    filter_upwards [isOpen_Ioo.mem_nhds htO] with u hu
    let base := G.taylorFrozenLengths n h u c
    have L0 : L 0 u=base := (initial n h u hu).1
    have Cdiff : HasFDerivAt Cct (fderiv ℝ Cct base) (L 0 u) := by
      rw [L0]
      have hstrict : base∈normalizedCircuitDomain X (finRotate _) a := by
        rw [show base=normalizedConstantMetricData X a (G.g (u,c)) from G.taylorFrozenLengths_eq_constant n h u c]
        exact (frozen n h u hu).length_domain
      exact (((actualNormalizedLengthDefect_contDiffOn X (finRotate _) (G.pos n h) a 1).contDiffAt
        ((isOpen_normalizedCircuitDomain X (finRotate _) a).mem_nhds hstrict)).differentiableAt
          (by decide)).hasFDerivAt
    have Join := Cdiff.comp_hasDerivAt 0 (initial n h u hu).2
    have Af := G.taylorCircuit_affine_zero_at_actual_frozen n h u c (hg n h u hu)
      (hDet n h u hu) (frozen n h u hu)
    have J0 : HasDerivAt (fun s=>Cct (L s u)) 0 0 := by
      have e : fderiv ℝ Cct base (a⁻¹ • G.taylorAffineTerm n h u c)=0 := by
        rw [map_smul,show fderiv ℝ Cct base (G.taylorAffineTerm n h u c)=0 from Af,smul_zero]
      rwa [e] at Join
    have E0 : (fun s=>∑ i : I,f i s u)=ᶠ[𝓝 (0:ℝ)] (fun s=>Cct (L s u)) := by
      have m0 : (0:ℝ)∈Ioo (-A) A := ⟨neg_neg_of_pos hA,hA⟩
      filter_upwards [isOpen_Ioo.mem_nhds m0] with s hs
      exact Ls s u (Ioo_subset_Icc_self hs) (T0I u hu)
    have Jsum : HasDerivAt (fun s=>∑ i : I,f i s u) (∑ i : I,deriv (fun s=>f i s u) 0) 0 :=
      HasDerivAt.fun_sum (fun i _=>((Hscale i u).differentiable (by decide) 0).hasDerivAt)
    exact Jsum.unique (J0.congr_of_eventuallyEq E0)
  have ftime (i : I) (s : ℝ) : ContDiff ℝ 3 (f i s) :=
    ((f5 (G.pos n h i)).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).of_le (by decide)
  have coefTime (i : I) : ContDiff ℝ 3 (fun u=>deriv (fun s=>f i s u) 0) := by
    let g : ℝ×ℝ→ℝ := fun z=>f i z.1 z.2
    have G5 : ContDiff ℝ 5 g := (f5 (G.pos n h i)).comp
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    have E : (fun u=>deriv (fun s=>f i s u) 0)=(fun u=>directional (1,0) g (0,u)) :=
      funext (deriv_slice_left g (G5.differentiable (by decide)) 0)
    rw [E]
    exact (directional_contDiff (1,0) g 3 (G5.of_le (by decide))).comp (contDiff_const.prodMk contDiff_id)
  have Z : (∑ i : I,iteratedDeriv j (f i 0) t)=0 := by
    rw [←iteratedDeriv_fun_sum (fun i _=>(ftime i 0).contDiffAt.of_le (by exact_mod_cast hj)),
      Zero.iteratedDeriv_eq,iteratedDeriv_const]
    simp only [ite_self]
  have V : (∑ i : I,iteratedDeriv j (fun u=>deriv (fun s=>f i s u) 0) t)=0 := by
    rw [←iteratedDeriv_fun_sum (fun i _=>(coefTime i).contDiffAt.of_le (by exact_mod_cast hj)),
      First.iteratedDeriv_eq,iteratedDeriv_const]
    simp only [ite_self]
  have A0 : iteratedDeriv j (G.hingeDefect n h) t=∑ i : I,iteratedDeriv j (f i a) t := by
    rw [←Act.iteratedDeriv_eq,iteratedDeriv_fun_sum (fun i _=>(ftime i a).contDiffAt.of_le (by exact_mod_cast hj))]
  have Bnd (i : I) :
      |iteratedDeriv j (f i a) t-iteratedDeriv j (f i 0) t-
        a*iteratedDeriv j (fun u=>deriv (fun s=>f i s u) 0) t|≤C₀*a^2/2 :=
    (H (G.pos n h i) j hj (q i) (marks n h i) a haI t (T0I t htO)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (bi _ j hj) (sq_nonneg a)) (by positivity))
  have SumEq : (∑ i : I,iteratedDeriv j (f i a) t)=
      ∑ i : I,(iteratedDeriv j (f i a) t-iteratedDeriv j (f i 0) t-
        a*iteratedDeriv j (fun u=>deriv (fun s=>f i s u) 0) t) := by
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum]
    rw [Z,V,mul_zero,sub_zero,sub_zero]
  rw [A0,SumEq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _=>Bnd i)).trans ?_)
  have hc : (Fintype.card I:ℝ)≤(N:ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast star n h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  calc
    _≤(N:ℝ)*(C₀*a^2/2) := mul_le_mul_of_nonneg_right hc (by positivity)
    _≤(N:ℝ)*(C₀*a^2) := mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg hC₀ (sq_nonneg a)]) (by positivity)
    _=(N:ℝ)*C₀*a^2 := by ring

#print axioms commonActualWedgeGram_C5
#print axioms original_actual_uniform_third_hinge_angle_jets
end
end SAQG.Sections.Gravity.ReggeInterpolation
