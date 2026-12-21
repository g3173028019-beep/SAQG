import Dynamics.ShearCommutingPrintedDensity
import Dynamics.MixedPairBoundary
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The original commuting density has a canonical C¹ representative on
the entire positive axis, including every higher diagonal opening.
The lower lip is computed from precisely the same commuting exposure
used for the spacelike response and for its positive closed form. -/
namespace SAQG.Full.Dynamics
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
set_option maxHeartbeats 660000

variable {ι : Type*} [Fintype ι]

private theorem positive_part_threeHalves (r : ℝ) :
    (max 0 r)^(3/2:ℝ)=r^(3/2:ℝ) := by
  by_cases H : 0≤r
  · rw [max_eq_right H]
  · rw [max_eq_left (le_of_not_ge H),Real.zero_rpow (by norm_num : (3/2:ℝ)≠0),
       Real.rpow_def_of_neg (lt_of_not_ge H),
       show (3/2:ℝ)*Real.pi=Real.pi/2+Real.pi by ring,
       Real.cos_add_pi,Real.cos_pi_div_two,neg_zero,mul_zero]

private theorem opening_threeHalves_difference (u t v : ℝ) (U : 0≤u) (V : 0≤v) :
    let g := fun r : ℝ => r^(3/2:ℝ)-(r-u)^(3/2:ℝ)
    0≤g t-g (t-v) ∧ (0<u → 0<v → 0<t → 0<g t-g (t-v)) := by
  intro g
  have H (r : ℝ) : HasDerivAt g ((3/2:ℝ)*(Real.sqrt r-Real.sqrt (r-u))) r := by
    have h := Real.hasDerivAt_rpow_const (x:=r) (p:=(3/2:ℝ)) (Or.inr (by norm_num))
    have h' := (Real.hasDerivAt_rpow_const (x:=r-u) (p:=(3/2:ℝ))
      (Or.inr (by norm_num))).comp r ((hasDerivAt_id r).sub_const u)
    convert h.sub h' using 1
    · rfl
    · rw [show (3/2:ℝ)-1=1/2 by norm_num,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow]
      ring
  have M : Monotone g := monotone_of_deriv_nonneg (fun r=>(H r).differentiableAt) (fun r=>by
    rw [(H r).deriv]
    exact mul_nonneg (by norm_num) (sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith))))
  refine ⟨sub_nonneg.2 (M (by linarith)),fun U V T=>?_⟩
  have S : StrictMonoOn g (Ici (0:ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (fun r _=>(H r).continuousAt.continuousWithinAt)
    intro r R
    rw [(H r).deriv]
    have R' : 0<r := by simpa using R
    refine mul_pos (by norm_num) (sub_pos.2 ?_)
    exact (Real.sqrt_lt_sqrt_iff_of_pos R').2 (by linarith)
  have G : g (max 0 (t-v))=g (t-v) := by
    by_cases E : 0≤t-v
    · rw [max_eq_right E]
    have Q (r : ℝ) (R : r≤0) : g r=0 := by
      unfold g
      rw [←positive_part_threeHalves r,←positive_part_threeHalves (r-u),
        max_eq_left R,max_eq_left (by linarith : r-u≤0),sub_self]
    rw [max_eq_left (le_of_not_ge E),Q _ le_rfl,Q _ (le_of_not_ge E)]
  have W : max 0 (t-v)<t := max_lt_iff.2 ⟨T,by linarith⟩
  have P0 : max 0 (t-v)∈Ici (0:ℝ) := Set.mem_Ici.mpr (le_max_left (0:ℝ) (t-v))
  have T0 : t∈Ici (0:ℝ) := Set.mem_Ici.mpr T.le
  exact sub_pos.2 (G ▸ S P0 T0 W)

private theorem diagonal_density_rectangle_sign (s y a b : ℝ)
    (S : 0<s) (A : 0≤a) (B : 0≤b) :
    let Q := commutingThreeHalves s (y+a+b)+commutingThreeHalves s y-
      commutingThreeHalves s (y+a)-commutingThreeHalves s (y+b)
    0≤Q ∧ (0<a → 0<b → 4*y<s → 0<Q) := by
  intro Q
  let t := 1-4*y/s
  let u := 4*a/s
  let v := 4*b/s
  let q := fun t : ℝ => t^(3/2:ℝ)
  have H (r : ℝ) : commutingThreeHalves s r=(s^2/(96*Real.pi))*q (1-4*r/s) := by
    simp [commutingThreeHalves,q,positive_part_threeHalves]
  have E : Q=(s^2/(96*Real.pi))*((q t-q (t-u))-(q (t-v)-q ((t-v)-u))) := by
    have E₁ : 1-4*(y+a+b)/s=(t-v)-u := by unfold t u v; ring
    have E₂ : 1-4*(y+a)/s=t-u := by unfold t u; ring
    have E₃ : 1-4*(y+b)/s=t-v := by unfold t v; ring
    unfold Q
    rw [H,H,H,H,E₁,E₂,E₃]
    change _*(q ((t-v)-u))+_*(q t)-_*(q (t-u))-_*(q (t-v))=_
    ring
  rw [E]
  have D := opening_threeHalves_difference u t v (div_nonneg (by positivity) S.le)
    (div_nonneg (by positivity) S.le)
  have C : 0<s^2/(96*Real.pi) := by positivity
  refine ⟨mul_nonneg C.le D.1,fun A B O=>mul_pos C (D.2 ?_ ?_ ?_)⟩
  · unfold u; positivity
  · unfold v; positivity
  · exact sub_pos.2 ((div_lt_one S).2 O)

theorem commuting_threeHalves_contDiff_positive (y : ℝ) :
    ContDiffOn ℝ 1 (fun s=>commutingThreeHalves s y) (Ioi 0) := by
  have H : ContDiffOn ℝ 1 (fun s : ℝ => 1-4*y/s) (Ioi 0) :=
    contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id (fun _ r=>(mem_Ioi.1 r).ne'))
  have P : ContDiff ℝ 1 (fun s : ℝ=>s^(3/2:ℝ)) :=
    Real.contDiff_rpow_const_of_le (n:=1) (by norm_num)
  have Q : ContDiffOn ℝ 1 (fun s : ℝ=>s^2/(96*Real.pi)) (Ioi 0) := by fun_prop
  simpa only [commutingThreeHalves,positive_part_threeHalves,Function.comp_apply] using
    Q.mul (P.comp_contDiffOn H)

theorem printed_commuting_Rho_contDiff_positive (m : ι→ℝ) (M x a b : ℝ) :
    ContDiffOn ℝ 1 (printedCommutingRho m M x a b) (Ioi 0) := by
  unfold printedCommutingRho
  exact contDiffOn_const.mul (ContDiffOn.sum (s:=Finset.univ) fun i _ =>
    (((commuting_threeHalves_contDiff_positive (m i+x+a+b)).add
      (commuting_threeHalves_contDiff_positive (m i+x))).sub
      (commuting_threeHalves_contDiff_positive (m i+x+a))).sub
      (commuting_threeHalves_contDiff_positive (m i+x+b)))

/-- Suppress zero and unphysical negative energies, not any genuine
threshold terms. The source's actual inertia and not its normalized
extension is used here. -/
def printedCommutingRep (m : ι→ℝ) (M x a b s : ℝ) : ℝ :=
  if 0<s then printedCommutingRho m M x a b s/(2*Real.pi*s^2) else 0

/-- Pointwise nonzero absorption all the way from the first actual
threshold, with no generic smoothness of the unintegrated square root. -/
theorem printed_commuting_density_strict_open (m : ι→ℝ) (M x a b s : ℝ) (i : ι)
    (M0 : 0<M) (A : 0<a) (B : 0<b) (S : 0<s) (E : 4*(m i+x)<s) :
    0<printedCommutingRep m M x a b s := by
  classical
  have C (j : ι) := diagonal_density_rectangle_sign s (m j+x) a b S A.le B.le
  rw [printedCommutingRep,ite_eq_left S]
  apply div_pos _ (by positivity)
  unfold printedCommutingRho
  apply mul_pos M0
  apply Finset.sum_pos'
  · exact fun j _=>(C j).1
  · exact ⟨i,Finset.mem_univ i,(C i).2 A B E⟩

theorem printed_commuting_rep_measurable (m : ι→ℝ) (M x a b : ℝ) :
    Measurable (printedCommutingRep m M x a b) := by
  unfold printedCommutingRep
  apply Measurable.ite measurableSet_Ioi _ measurable_const
  unfold printedCommutingRho commutingThreeHalves
  fun_prop

theorem printed_commuting_weight_locally_lipschitz (m : ι→ℝ) (M x a b l r : ℝ) (L : 0<l) :
    ∃ C : ℝ≥0, LipschitzOnWith C (weightedSpectralDensity (printedCommutingRep m M x a b)) (Icc l r) := by
  have A : ContDiffOn ℝ 1 (fun s : ℝ => s*(printedCommutingRho m M x a b s/(2*Real.pi*s^2))) (Ioi 0) :=
    contDiffOn_id.mul ((printed_commuting_Rho_contDiff_positive m M x a b).div
      (by fun_prop) (fun s S=>mul_ne_zero (by positivity) (pow_ne_zero 2 (mem_Ioi.1 S).ne')))
  have B : Icc l r ⊆ Ioi (0:ℝ) := fun _ S=>L.trans_le S.1
  obtain ⟨C,hC⟩ := (A.mono B).exists_lipschitzOnWith one_ne_zero (convex_Icc l r) isCompact_Icc
  refine ⟨C,?_⟩
  intro s S t T
  have E (u : ℝ) (U : u∈Icc l r) :
      weightedSpectralDensity (printedCommutingRep m M x a b) u=
        u*(printedCommutingRho m M x a b u/(2*Real.pi*u^2)) := by
    have Q : 0<u := B U
    simp only [weightedSpectralDensity, printedCommutingRep, ite_eq_left Q]
  rw [E s S,E t T]
  exact hC S T

private theorem commuting_raw_density_measurable (m : ι→ℝ) (M x a b : ℝ) :
    Measurable (actualCommutingDensity m M x a b) := by
  unfold actualCommutingDensity
  let _ : IsFiniteMeasure (exposureMeasure a b) := by unfold exposureMeasure; infer_instance
  apply Finset.measurable_sum
  intro i _
  have D : Measurable (fun p : ℝ×(ℝ×ℝ)=>commutingPairDensity M (commutingControlMass m x i p.2) p.1) := by
    unfold commutingPairDensity commutingControlMass oneBranchPairDensity pairDiscriminant
    apply Measurable.ite
    · exact measurableSet_lt (by fun_prop) measurable_fst
    · fun_prop
    · exact measurable_const
  exact D.lintegral_prod_right'

theorem printed_commuting_rn_representative (m : ι→ℝ) (M x a b δ : ℝ)
    (M0 : 0<M) (X : 0≤x) (A : 0≤a) (B : 0≤b) (D : 0<δ) (G : ∀ i,δ≤m i) :
    let P := commutingPhysicalShear m M x a b δ M0.le X D G
    P.mu ≪ (volume : Measure ℝ) ∧
    printedCommutingRep m M x a b=ᵐ[volume] spectralDensity P := by
  intro P
  let _ : IsFiniteMeasure P.mu := P.finite
  have H : P.mu=volume.withDensity (actualCommutingDensity m M x a b) :=
    actual_commuting_same_measure_density m M x a b δ M0.le X D G
  refine ⟨H.symm ▸ withDensity_absolutelyContinuous _ _,?_⟩
  have R : P.mu.rnDeriv volume=ᵐ[volume] actualCommutingDensity m M x a b := by
    rw [H]
    exact Measure.rnDeriv_withDensity volume (commuting_raw_density_measurable m M x a b)
  filter_upwards [R, gapSpectralDensity_ae P,
    actual_commuting_rho_printed_ae m M x a b δ M0 X A B D G] with s r g ρ
  by_cases S : 0<s
  · have N : (2*Real.pi*s^2)≠0 := by positivity
    unfold spectralDensity
    rw [printedCommutingRep,ite_eq_left S,r,←ρ S]
    field_simp [N]
  · have L : ¬P.minGap≤s := fun H=>(not_lt_of_ge (le_of_not_gt S)) (P.gap_pos.trans_le H)
    rw [printedCommutingRep,ite_eq_right S,←g,gapSpectralDensity,ite_eq_right L]

/-- The exact source complex clamped response, with the existing mixed
normalization set to one since this P already carries the physical M. -/
def commutingClampedComplex (P : PositiveShearMeasure) (z : ℂ) : ℂ :=
  pairResponseComplex P (32*Real.pi^2) z

theorem actual_commuting_lower_lip (m : ι→ℝ) (M x a b δ s r : ℝ)
    (M0 : 0<M) (X : 0≤x) (A : 0≤a) (B : 0≤b) (D : 0<δ) (G : ∀ i,δ≤m i)
    (R : 0<r) (L : 0<s-r) :
    let P := commutingPhysicalShear m M x a b δ M0.le X D G
    let p := printedCommutingRep m M x a b
    let K := pairLipValue p (32*Real.pi^2) s r
    Tendsto (fun ε=>commutingClampedComplex P (SAQG.Release.Boundary.denominator s ε 0))
      (𝓝[>] (0:ℝ)) (𝓝 K) ∧ -2*K.im=printedCommutingRho m M x a b s := by
  intro P p K
  obtain ⟨C,hC⟩ := printed_commuting_weight_locally_lipschitz m M x a b (s-r) (s+r) L
  have hLip (y : ℝ) (Y : |y-s|<r) :
      |weightedSpectralDensity p y-weightedSpectralDensity p s|≤(C:ℝ)*|y-s| := by
    obtain ⟨Y₁,Y₂⟩ := abs_lt.1 Y
    have YI : y∈Icc (s-r) (s+r) := ⟨by linarith,by linarith⟩
    have SI : s∈Icc (s-r) (s+r) := ⟨by linarith,by linarith⟩
    simpa [Real.dist_eq,p] using hC.dist_le_mul y YI s SI
  have hP := printed_commuting_rn_representative m M x a b δ M0 X A B D G
  have hM : Measurable (weightedSpectralDensity p) := measurable_id.mul (printed_commuting_rep_measurable m M x a b)
  have hPV := SAQG.Release.PrincipalValue.stieltjes_full_boundary (weightedSpectralDensity p) s r C R
    C.coe_nonneg hM hLip (weightedSpectralDensity_integrable_tail P p hP.2)
  have hD : Tendsto (fun ε=>SAQG.Release.Boundary.denominator s ε 0) (𝓝[>] (0:ℝ)) (𝓝 (-(s:ℂ))) := by
    have hD : Continuous (fun ε => SAQG.Release.Boundary.denominator s ε 0) := by
      unfold SAQG.Release.Boundary.denominator
      fun_prop
    simpa [SAQG.Release.Boundary.denominator] using
      (hD.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have T := (hD.mul_const (((32*Real.pi^2)/(32*Real.pi^2):ℝ):ℂ)).mul hPV
  refine ⟨T.congr' (.of_forall fun ε=>(pair_resolvent_lip P _ s ε hP.1 p hP.2).symm),?_⟩
  have S : 0<s := by linarith
  unfold K
  rw [pairLip_normalization,clampedPairAbsorption]
  change 2*Real.pi*(32*Real.pi^2/(32*Real.pi^2))*s^2*(printedCommutingRep m M x a b s)=_
  rw [printedCommutingRep,ite_eq_left S,div_self (by positivity : 32*Real.pi^2≠0)]
  field_simp [Real.pi_ne_zero,S.ne']

#print axioms commuting_threeHalves_contDiff_positive
#print axioms printed_commuting_density_strict_open
#print axioms printed_commuting_rn_representative
#print axioms actual_commuting_lower_lip
end
end SAQG.Full.Dynamics
