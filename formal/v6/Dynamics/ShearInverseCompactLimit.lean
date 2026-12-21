import Dynamics.ShearReleasedAtomicSigns
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Module

/-! §15.1 positive inverse weak-limit step, separated from proving that
every finite inverse has the required representation. Compact r=1/(1+s)
keeps proved finite inverse inertia; r=0 is the infinite-frequency
constant and r=1 is excluded by the nonzero static mass identity. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 695000

abbrev ClampedCompactPole := Icc (0:ℝ) 1

instance : CompactSpace ClampedCompactPole := isCompact_iff_compactSpace.mp isCompact_Icc

def compactPoleZero : ClampedCompactPole := ⟨0,le_rfl,zero_le_one⟩
def compactPoleOne : ClampedCompactPole := ⟨1,zero_le_one,le_rfl⟩

def compactInverseDen (z : ℝ) (r : ClampedCompactPole) : ℝ :=
  1-(r:ℝ)+z*(r:ℝ)

def compactInverseProbe (z : ℝ) (r : ClampedCompactPole) : ℝ :=
  (1-(r:ℝ))/compactInverseDen z r

private theorem compact_inverse_den_pos (z : ℝ) (Z : 0<z) (r : ClampedCompactPole) :
    0<compactInverseDen z r := by
  unfold compactInverseDen
  by_cases H : (r:ℝ)<1
  · exact add_pos_of_pos_of_nonneg (sub_pos.2 H) (mul_nonneg Z.le r.property.1)
  · have E : (r:ℝ)=1 := le_antisymm r.property.2 (le_of_not_gt H)
    rw [E,sub_self,mul_one,zero_add]
    exact Z

private theorem compact_inverse_probe_continuous (z : ℝ) (Z : 0<z) :
    Continuous (compactInverseProbe z) := by
  have N : Continuous (fun r : ClampedCompactPole => 1-(r:ℝ)) :=
    continuous_const.sub continuous_subtypeVal
  have D : Continuous (compactInverseDen z) :=
    N.add (continuous_const.mul continuous_subtypeVal)
  exact N.div D (fun r=>(compact_inverse_den_pos z Z r).ne')

private theorem compact_inverse_probe_bounds (z : ℝ) (Z : 0<z) (r : ClampedCompactPole) :
    compactInverseProbe z r∈Icc (0:ℝ) 1 := by
  have P := compact_inverse_den_pos z Z r
  unfold compactInverseProbe
  refine ⟨div_nonneg (sub_nonneg.2 r.property.2) P.le,(div_le_one P).2 ?_⟩
  unfold compactInverseDen
  exact le_add_of_nonneg_right (mul_nonneg Z.le r.property.1)

def compactInverseRead (F z : ℝ) (ν : ProbabilityMeasure ClampedCompactPole) : ℝ :=
  F*∫ r,compactInverseProbe z r ∂(ν:Measure _)

/-- Just the weak compactness step for genuine bounded positive mass.
No unchecked inverse law is inferred from the finite sign lemma. -/
theorem compact_inverse_positive_weak_limit (F : ℝ)
    (μ : ℕ→ProbabilityMeasure ClampedCompactPole) (Q : ℝ→ℝ)
    (H : ∀ z>0,Tendsto (fun n => compactInverseRead F z (μ n)) atTop (𝓝 (Q z))) :
    ∃ ν : ProbabilityMeasure ClampedCompactPole, ∀ z>0, compactInverseRead F z ν=Q z := by
  obtain ⟨ν,hν⟩ := exists_clusterPt_of_compactSpace (Filter.map μ atTop)
  refine ⟨ν,fun z Z=>?_⟩
  let f := compactInverseRead F z
  have C : Continuous f := by
    unfold f compactInverseRead
    exact (ProbabilityMeasure.continuous_integral_of_continuous_of_compactSpace
      (compact_inverse_probe_continuous z Z)).const_mul F
  let L := 𝓝 ν ⊓ Filter.map μ atTop
  have : L.NeBot := hν
  have G : Tendsto f L (𝓝 (f ν)) := C.continuousAt.mono_left inf_le_left
  have M : Tendsto f (Filter.map μ atTop) (𝓝 (Q z)) :=
    (tendsto_map'_iff (f:=f) (g:=μ)).2 (H z Z)
  have J : Tendsto f L (𝓝 (Q z)) := M.mono_left inf_le_right
  exact tendsto_nhds_unique G J

/-- The right limit of the static response removes the apparent atom at
the zero squared frequency. Infinity is a different endpoint, r=0. -/
theorem compact_inverse_static_forbids_zero_pole (ν : ProbabilityMeasure ClampedCompactPole)
    (F : ℝ) (F0 : 0<F) (H : Tendsto (fun z=>compactInverseRead F z ν) (𝓝[>] (0:ℝ)) (𝓝 F)) :
    (ν:Measure ClampedCompactPole) {compactPoleOne}=0 := by
  let R : Set ClampedCompactPole := {compactPoleOne}ᶜ
  have Rm : MeasurableSet R := (measurableSet_singleton compactPoleOne).compl
  let g : ClampedCompactPole→ℝ := R.indicator (fun _=>1)
  have G (r : ClampedCompactPole) :
      Tendsto (fun z=>compactInverseProbe z r) (𝓝[>] (0:ℝ)) (𝓝 (g r)) := by
    by_cases E : r=compactPoleOne
    · subst r
      have Q (z : ℝ) : compactInverseProbe z compactPoleOne=0 := by simp [compactInverseProbe,compactPoleOne]
      have g0 : g compactPoleOne=0 := by simp [g,R]
      simpa only [Q,g0] using
        (tendsto_const_nhds (x:=(0:ℝ)) : Tendsto (fun _ : ℝ=>(0:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0))
    · have T : (r:ℝ)≠1 := fun E' => E (Subtype.ext E')
      have P : 0<1-(r:ℝ) := sub_pos.2 (lt_of_le_of_ne r.property.2 T)
      have C : ContinuousAt (fun z=>compactInverseProbe z r) 0 := by
        have D : Continuous (fun z : ℝ=>compactInverseDen z r) :=
          continuous_const.add (continuous_id.mul continuous_const)
        exact continuousAt_const.div D.continuousAt (by
          change 1-(r:ℝ)+(0:ℝ)*(r:ℝ)≠0
          simpa only [zero_mul,add_zero] using P.ne')
      have Q : compactInverseProbe 0 r=g r := by
        unfold g R compactInverseProbe compactInverseDen
        simp only [Set.mem_compl_iff,Set.mem_singleton_iff,E,not_false_eq_true,Set.indicator_of_mem,
          zero_mul,add_zero,div_self P.ne']
      rw [←Q]
      exact C.tendsto.mono_left nhdsWithin_le_nhds
  have J := tendsto_integral_filter_of_dominated_convergence (F:=compactInverseProbe) (f:=g)
    (μ:=(ν:Measure ClampedCompactPole)) (bound:=fun _=>1)
    (by
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z Z
      exact (compact_inverse_probe_continuous z Z).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z Z
      exact Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs,abs_of_nonneg (compact_inverse_probe_bounds z Z r).1]
        exact (compact_inverse_probe_bounds z Z r).2)
    (integrable_const _) (.of_forall G)
  have W := tendsto_nhds_unique (J.const_mul F) H
  have U : (∫ r,g r ∂(ν:Measure ClampedCompactPole))=1 := by nlinarith
  unfold g at U
  rw [integral_indicator Rm,setIntegral_const,smul_eq_mul,mul_one,measureReal_def] at U
  have S : (ν:Measure ClampedCompactPole) R=1 :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp (by simpa using U)
  have K := measure_add_measure_compl (μ:=(ν:Measure ClampedCompactPole)) (measurableSet_singleton compactPoleOne)
  change (ν:Measure ClampedCompactPole) {compactPoleOne}+(ν:Measure ClampedCompactPole) R=
    (ν:Measure ClampedCompactPole) univ at K
  rw [S,measure_univ] at K
  have E := congrArg ENNReal.toReal K
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.one_ne_top,ENNReal.toReal_one] at E
  by_contra H
  have P := ENNReal.toReal_pos H (measure_ne_top _ _)
  linarith

def compactPoleInterior : Set ClampedCompactPole :=
  ({compactPoleZero, compactPoleOne} : Set ClampedCompactPole)ᶜ

def compactPoleToSquaredFrequency (r : ClampedCompactPole) : ℝ := (1-(r:ℝ))/(r:ℝ)

private theorem compact_interior_actual_pos {r : ClampedCompactPole} (R : r∈compactPoleInterior) :
    0<(r:ℝ) ∧ (r:ℝ)<1 := by
  have RR : r≠compactPoleZero ∧ r≠compactPoleOne := by simpa [compactPoleInterior] using R
  refine ⟨lt_of_le_of_ne r.property.1 (fun h=>RR.1 (Subtype.ext h.symm)),
    lt_of_le_of_ne r.property.2 (fun h=>RR.2 (Subtype.ext h))⟩

private theorem compact_pole_read_exact (z : ℝ) (Z : 0<z)
    (r : ClampedCompactPole) (R : r∈compactPoleInterior) :
    compactInverseProbe z r =
      compactPoleToSquaredFrequency r/(compactPoleToSquaredFrequency r+z) := by
  have H := compact_interior_actual_pos R
  have Q : 0<compactPoleToSquaredFrequency r+z :=
    add_pos (div_pos (sub_pos.2 H.2) H.1) Z
  unfold compactInverseProbe compactPoleToSquaredFrequency compactInverseDen
  field_simp [(compact_inverse_den_pos z Z r).ne',H.1.ne',Q.ne']

/-- Recover the actual nonnegative constant from the infinity atom, and
the true positive-frequency measure from the interior. No spectral mass
is lost at frequency zero. -/
theorem compact_inverse_extract_inertia (ν : ProbabilityMeasure ClampedCompactPole)
    (F : ℝ) (F0 : 0<F)
    (H : Tendsto (fun z=>compactInverseRead F z ν) (𝓝[>] (0:ℝ)) (𝓝 F)) :
    ∃ c≥0, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ s ∂μ, 0<s) ∧
      F=c+μ.real univ ∧ ∀ z>0, compactInverseRead F z ν=c+∫ s,s/(s+z) ∂μ := by
  let N := (ν:Measure ClampedCompactPole)
  let s := compactPoleToSquaredFrequency
  let J := compactPoleInterior
  let first : Set ClampedCompactPole := {compactPoleZero}
  let last : Set ClampedCompactPole := {compactPoleOne}
  let c := F*N.real first
  let U := (N.restrict J).map s
  let μ := ENNReal.ofReal F • U
  have hJ : MeasurableSet J := by
    unfold J compactPoleInterior
    exact (Set.toFinite _).measurableSet.compl
  have hf : MeasurableSet first := measurableSet_singleton _
  have hl : MeasurableSet last := measurableSet_singleton _
  have hs : Measurable s := by unfold s compactPoleToSquaredFrequency; fun_prop
  let _ : IsFiniteMeasure N := by unfold N; infer_instance
  let _ : IsFiniteMeasure U := (N.restrict J).isFiniteMeasure_map _
  have hm : IsFiniteMeasure μ := U.smul_finite ENNReal.ofReal_ne_top
  have last0 : N last=0 := compact_inverse_static_forbids_zero_pole ν F F0 H
  have Z0 : compactPoleZero≠compactPoleOne := by
    intro H
    have E := congrArg (fun r : ClampedCompactPole => (r:ℝ)) H
    norm_num [compactPoleZero,compactPoleOne] at E
  have J0 : Disjoint first last := by
    apply Set.disjoint_left.2
    intro r R T
    exact Z0 (R.symm.trans T)
  have MU : N first+N J=1 := by
    have HH := measure_add_measure_compl (μ:=N) (hf.union hl)
    have HU : N (first∪last)=N first := by rw [measure_union J0 hl,last0,add_zero]
    change N (first∪last)+N J=N univ at HH
    rw [HU] at HH
    simpa [N] using HH
  have S : N.real first+N.real J=1 := by
    rw [measureReal_def,measureReal_def,←ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),MU,ENNReal.toReal_one]
  refine ⟨c,by unfold c; positivity,μ,hm,?_,?_,?_⟩
  · have HH : ∀ᵐ s ∂U,0<s := by
      unfold U
      rw [ae_map_iff (p:=fun t : ℝ=>0<t) hs.aemeasurable (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))]
      filter_upwards [ae_restrict_mem (μ:=N) hJ] with r R
      exact div_pos (sub_pos.2 (compact_interior_actual_pos R).2) (compact_interior_actual_pos R).1
    exact Measure.ae_smul_measure HH (ENNReal.ofReal F)
  · have E : μ.real univ=F*N.real J := by
      unfold μ U
      rw [measureReal_def,smul_apply,smul_eq_mul,Measure.map_apply hs MeasurableSet.univ,
        preimage_univ,Measure.restrict_apply_univ,ENNReal.toReal_mul,ENNReal.toReal_ofReal F0.le]
      rfl
    rw [E]
    unfold c
    nlinarith
  · intro z Z
    have K := compact_inverse_probe_continuous z Z
    have I : Integrable (compactInverseProbe z) N :=
      (integrable_const (1:ℝ)).mono' K.aestronglyMeasurable (Eventually.of_forall (fun r=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (compact_inverse_probe_bounds z Z r).1]
        exact (compact_inverse_probe_bounds z Z r).2))
    have Eq (r : ClampedCompactPole) : compactInverseProbe z r =
        first.indicator (fun _=>(1:ℝ)) r+J.indicator (compactInverseProbe z) r := by
      by_cases A : r=compactPoleZero
      · subst r; simp [first,J,compactPoleInterior,compactInverseProbe,compactInverseDen,compactPoleZero]
      by_cases B : r=compactPoleOne
      · subst r
        have h : compactPoleOne∉first := Ne.symm Z0
        have j : compactPoleOne∉J := by simp [J,compactPoleInterior]
        rw [indicator_of_notMem h,indicator_of_notMem j]
        simp [compactInverseProbe,compactPoleOne]
      · have P : r∈J := by simp [J,compactPoleInterior,A,B]
        have h : r∉first := A
        simp only [indicator_of_notMem h,indicator_of_mem P,zero_add]
    have IX : Integrable (first.indicator (fun _ : ClampedCompactPole=>(1:ℝ))) N :=
      (integrable_const _).indicator hf
    have IY : Integrable (J.indicator (compactInverseProbe z)) N := I.indicator hJ
    have BU (t : ℝ) : Measurable (fun u : ℝ => u/(u+t)) :=
      measurable_id.div (measurable_id.add measurable_const)
    unfold compactInverseRead
    simp_rw [Eq]
    rw [integral_add IX IY,integral_indicator hf,integral_indicator hJ,setIntegral_const,smul_eq_mul,mul_one]
    change F*(N.real first+∫ r,compactInverseProbe z r ∂N.restrict J)=_
    unfold μ U
    rw [integral_smul_measure,ENNReal.toReal_ofReal F0.le,smul_eq_mul,
      integral_map hs.aemeasurable (BU z).aestronglyMeasurable]
    have B : (∫ r,compactInverseProbe z r ∂N.restrict J)=∫ r,s r/(s r+z) ∂N.restrict J := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=N) hJ] with r R
      exact compact_pole_read_exact z Z r R
    rw [B]
    unfold c
    ring

def compactNodeOfPositive (s : ℝ) (S : 0<s) : ClampedCompactPole :=
  ⟨1/(1+s),by positivity,(div_le_one (by positivity)).2 (by linarith)⟩

private theorem compact_node_read (s z : ℝ) (S : 0<s) (Z : 0<z) :
    compactInverseProbe z (compactNodeOfPositive s S)=s/(s+z) := by
  unfold compactInverseProbe compactInverseDen compactNodeOfPositive
  dsimp only
  have P : 0<1+s := by positivity
  have H : 1-1/(1+s)+z*(1/(1+s))=(s+z)/(1+s) := by field_simp [P.ne']; ring
  have K : 1-1/(1+s)=s/(1+s) := by field_simp [P.ne']; ring
  rw [H,K]
  field_simp [P.ne',show s+z≠0 by positivity]

/-- The finite clamped law, with its original total inertia, is literally
a probability measure on compact frequencies after scaling by F. -/
theorem compact_inverse_finite_poles {ι : Type*} [Fintype ι] (F c : ℝ) (s w : ι→ℝ)
    (F0 : 0<F) (C : 0≤c) (S : ∀ i,0<s i) (W : ∀ i,0≤w i)
    (R : c+∑ i,w i=F) :
    ∃ ν : ProbabilityMeasure ClampedCompactPole, ∀ z>0,
      compactInverseRead F z ν=c+∑ i,w i*(s i/(s i+z)) := by
  let U := ENNReal.ofReal (c/F) • Measure.dirac compactPoleZero
  let V i := ENNReal.ofReal (w i/F) • Measure.dirac (compactNodeOfPositive (s i) (S i))
  let μ := U+∑ i,V i
  have T : μ univ=1 := by
    unfold μ U V
    rw [add_apply,←Measure.sum_fintype,
      Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [smul_apply,smul_eq_mul,Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ,Pi.one_apply,mul_one]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>div_nonneg (W i) F0.le),
      ←ENNReal.ofReal_add (div_nonneg C F0.le) (Finset.sum_nonneg fun i _=>div_nonneg (W i) F0.le),
      ←Finset.sum_div,←add_div,R,div_self F0.ne',ENNReal.ofReal_one]
  let ν : ProbabilityMeasure ClampedCompactPole := ⟨μ,⟨T⟩⟩
  refine ⟨ν,fun z Z=>?_⟩
  let f := compactInverseProbe z
  have IU : Integrable f U := (integrable_dirac (f:=f) (a:=compactPoleZero) (by finiteness)).smul_measure
    ENNReal.ofReal_ne_top
  have IV (i : ι) : Integrable f (V i) :=
    (integrable_dirac (f:=f) (a:=compactNodeOfPositive (s i) (S i)) (by finiteness)).smul_measure
      ENNReal.ofReal_ne_top
  have IF : Integrable f (∑ i,V i) := integrable_finsetSum_measure.2 (fun i _=>IV i)
  have E (i : ι) : (∫ x,f x ∂V i)=(w i/F)*(s i/(s i+z)) := by
    unfold V f
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (div_nonneg (W i) F0.le),
      smul_eq_mul,compact_node_read _ _ (S i) Z]
  have Q : (∫ x,f x ∂U)=c/F := by
    unfold U f
    have E0 : compactInverseProbe z compactPoleZero=1 := by
      simp [compactInverseProbe,compactInverseDen,compactPoleZero]
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (div_nonneg C F0.le),
      smul_eq_mul,E0,mul_one]
  change F*(∫ x,f x ∂(U+∑ i,V i))=_
  rw [integral_add_measure IU IF,integral_finsetSum_measure (fun i _=>IV i),Q]
  simp_rw [E]
  rw [mul_add,Finset.mul_sum]
  have div0 (x y : ℝ) : F*(x/F*y)=x*y := by field_simp [F0.ne']
  simp_rw [div0]
  have E0 : F*(c/F)=c := by field_simp [F0.ne']
  rw [E0]

/-- Combine a sequence of actual finite clamped inertia laws with the
original static identity. This is the positive measure pass to the
continuum, not an assumption that the continuum result already holds. -/
theorem actual_positive_inverse_from_finite_laws (F : ℝ) (F0 : 0<F)
    (c : ℕ→ℝ) (n : ℕ→ℕ) (s w : ∀ k,Fin (n k)→ℝ)
    (C : ∀ k,0≤c k) (S : ∀ k i,0<s k i) (W : ∀ k i,0≤w k i)
    (Mass : ∀ k,c k+∑ i,w k i=F) (Q : ℝ→ℝ)
    (A : ∀ z>0,Tendsto (fun k=>c k+∑ i,w k i*(s k i/(s k i+z))) atTop (𝓝 (Q z)))
    (H : Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 F)) :
    ∃ c≥0, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ s ∂μ,0<s) ∧
      F=c+μ.real univ ∧ ∀ z>0,Q z=c+∫ s,s/(s+z) ∂μ := by
  choose ν Eq using (fun k => compact_inverse_finite_poles F (c k) (s k) (w k)
    F0 (C k) (S k) (W k) (Mass k))
  obtain ⟨P,HP⟩ := compact_inverse_positive_weak_limit F ν Q
    (fun z Z => (A z Z).congr' (.of_forall fun k=>(Eq k z Z).symm))
  have T : Tendsto (fun z=>compactInverseRead F z P) (𝓝[>] (0:ℝ)) (𝓝 F) := by
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z Z using (HP z Z).symm
  obtain ⟨c,C,μ,U,V,M,J⟩ := compact_inverse_extract_inertia P F F0 T
  exact ⟨c,C,μ,U,V,M,fun z Z=>(HP z Z).symm.trans (J z Z)⟩

#print axioms actual_positive_inverse_from_finite_laws
#print axioms compact_inverse_extract_inertia
#print axioms compact_inverse_positive_weak_limit
#print axioms compact_inverse_static_forbids_zero_pole
end
end SAQG.Full.Dynamics
