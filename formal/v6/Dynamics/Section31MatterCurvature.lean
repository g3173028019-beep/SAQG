import Dynamics.LowestLoadedRatio
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Original §31.1 strict concavity of the actual lowest loaded squared
mass, proved without choosing a differentiable spectral frame. The
global first chart is evaluated on exactly the measured rank-one load. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedChart
open Set Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def chartRegularSecond (S : SpectralPort ι) (j : ι) (y : ℝ) : ℝ :=
  ∑ i∈Finset.univ.erase j, (2*S.w i)/(baseGap S i-y)^3

def chartCurvature (S : SpectralPort ι) (j : ι) (y : ℝ) : ℝ :=
  let d := y-baseGap S j
  let D := chartDen S j y
  let N := S.w j+d^2*regularSlope S j y
  ((2*d)*regularSlope S j y+d^2*chartRegularSecond S j y)/D^2 +
    (2*N*(regularSum S j y+d*regularSlope S j y))/D^3

omit [Nonempty ι] in
theorem chart_aux_first_hasDerivAt (S : SpectralPort ι) (j : ι) (y : ℝ)
    (H : ∀ i, i≠j → 0<baseGap S i-y) :
    HasDerivAt (regularSum S j) (regularSlope S j y) y := by
  unfold regularSum regularSlope
  apply HasDerivAt.fun_sum
  intro i I
  have h := (H i (Finset.mem_erase.mp I).1).ne'
  have Q := (hasDerivAt_const y (S.w i)).div ((hasDerivAt_id y).const_sub (baseGap S i)) h
  change HasDerivAt ((fun _ : ℝ=>S.w i)/fun v=>baseGap S i-id v)
    (S.w i/(baseGap S i-y)^2) y
  simpa only [id_eq,zero_mul,mul_neg_one,zero_sub,neg_neg] using Q

omit [Nonempty ι] in
theorem chart_aux_second_hasDerivAt (S : SpectralPort ι) (j : ι) (y : ℝ)
    (H : ∀ i, i≠j → 0<baseGap S i-y) :
    HasDerivAt (regularSlope S j) (chartRegularSecond S j y) y := by
  unfold regularSlope chartRegularSecond
  apply HasDerivAt.fun_sum
  intro i I
  have h := (H i (Finset.mem_erase.mp I).1).ne'
  have Q := (hasDerivAt_const y (S.w i)).div
    (((hasDerivAt_id y).const_sub (baseGap S i)).pow 2) (pow_ne_zero 2 h)
  convert Q using 1
  · rfl
  · simp only [Pi.pow_apply,id_eq,zero_mul,zero_sub,show (2:ℕ)-1=1 by norm_num,
      pow_one,Nat.cast_ofNat,mul_neg_one]
    field_simp [h]

omit [Nonempty ι] in
theorem load_chart_hasDerivAt (S : SpectralPort ι) (j : ι) (y : ℝ)
    (H : ∀ i, i≠j → 0<baseGap S i-y) (D : chartDen S j y≠0) :
    HasDerivAt (loadChart S j) (chartSlope S j y) y := by
  have N := (hasDerivAt_id y).sub_const (baseGap S j)
  have E := (N.mul (chart_aux_first_hasDerivAt S j y H)).const_sub (S.w j)
  have Q := N.div E D
  convert Q using 1
  · rfl
  · unfold chartSlope chartDen
    simp only [id_eq,Pi.mul_apply]
    ring

omit [Nonempty ι] in
theorem chart_slope_hasDerivAt (S : SpectralPort ι) (j : ι) (y : ℝ)
    (H : ∀ i, i≠j → 0<baseGap S i-y) (D : chartDen S j y≠0) :
    HasDerivAt (chartSlope S j) (chartCurvature S j y) y := by
  let f : ℝ→ℝ := fun z=>z-baseGap S j
  have N : HasDerivAt f 1 y := (hasDerivAt_id y).sub_const _
  have E := (N.mul (chart_aux_first_hasDerivAt S j y H)).const_sub (S.w j)
  have K := ((N.pow 2).mul (chart_aux_second_hasDerivAt S j y H)).const_add (S.w j)
  have L := K.div (E.pow 2) (pow_ne_zero 2 D)
  convert L using 1
  · rfl
  · unfold chartCurvature
    dsimp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply,Pi.sub_apply,id_eq]
    unfold f
    unfold chartDen at D ⊢
    simp only [show (2:ℕ)-1=1 by norm_num,Nat.cast_ofNat,pow_one,mul_one,one_mul]
    field_simp [D]
    ring

theorem actual_first_chart_data (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ)
    (hc : 0≤c) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    let y := lowest S c
    (∀ i≠B.first, 0<baseGap S i-y) ∧ 0≤y-baseGap S B.first ∧
    0<chartDen S B.first y ∧ 0<chartSlope S B.first y ∧
    0<chartCurvature S B.first y := by
  intro y
  have F : baseGap S B.first≤y := basal_floor S B c hc
  have A : ∀ i≠B.first, 0<baseGap S i-y := by
    intro i I
    apply sub_pos.2
    rcases hc.eq_or_lt with H|H
    · have E : c=0 := H.symm
      dsimp [y]
      rw [E,zero_load_first S B]
      exact (B.strictly_first B.second B.different.symm).trans_le (B.second_le i I)
    · exact ((lowest_in_first_gap S B c H hv hDist).2.trans_le (B.second_le i I))
  have J : 0<chartDen S B.first y := by
    rcases hc.eq_or_lt with E|E
    · have H : c=0 := E.symm
      dsimp [y]
      rw [H,zero_load_first S B,chartDen,sub_self,zero_mul,sub_zero]
      exact hv _
    · by_contra! N
      have T := chart_inverts_actual S B c hc hv hDist
      change (y-baseGap S B.first)/chartDen S B.first y=c at T
      exact E.not_ge (T ▸ div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 F) N)
  have U : 0<regularSum S B.first y := by
    unfold regularSum
    exact Finset.sum_pos' (fun i I => div_nonneg (S.w_nonneg i) (A i (Finset.mem_erase.mp I).1).le)
      ⟨B.second,Finset.mem_erase.mpr ⟨B.different.symm,Finset.mem_univ _⟩,
        div_pos (hv _) (A _ B.different.symm)⟩
  have V : 0≤regularSlope S B.first y :=
    Finset.sum_nonneg fun i _=>div_nonneg (S.w_nonneg i) (sq_nonneg _)
  have W : 0≤chartRegularSecond S B.first y := by
    unfold chartRegularSecond
    exact Finset.sum_nonneg fun i I=>div_nonneg (by positivity [S.w_nonneg i])
      (pow_nonneg (A i (Finset.mem_erase.mp I).1).le 3)
  have N : 0<S.w B.first+(y-baseGap S B.first)^2*regularSlope S B.first y :=
    add_pos_of_pos_of_nonneg (hv _) (mul_nonneg (sq_nonneg _) V)
  refine ⟨A,sub_nonneg.2 F,J,div_pos N (sq_pos_of_pos J),?_⟩
  have P : 0<regularSum S B.first y+(y-baseGap S B.first)*regularSlope S B.first y :=
    add_pos_of_pos_of_nonneg U (mul_nonneg (sub_nonneg.2 F) V)
  exact add_pos_of_nonneg_of_pos
    (div_nonneg (add_nonneg (mul_nonneg (by positivity [sub_nonneg.2 F]) V)
      (mul_nonneg (sq_nonneg _) W)) (sq_nonneg _))
    (div_pos (by positivity) (pow_pos J 3))

/-- Same actual loaded first eigenvalue, with its measured port weight. -/
def actualMatterSlope (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ) : ℝ :=
  (chartSlope S B.first (lowest S c))⁻¹

theorem actual_matter_hasDerivAt (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ)
    (hc : 0<c) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    HasDerivAt (lowest S) (actualMatterSlope S B c) c := by
  unfold actualMatterSlope
  rw [chart_inverse_slope_weight S B c hc.le hv hDist]
  exact lowest_hasDerivAt S B c hc hv hDist

/-- Strict measured concavity at every interior proper rank-one load. -/
theorem actual_rank_one_matter_curvature (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ)
    (hc : 0<c) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    let r := actualMatterSlope S B c
    let C := chartCurvature S B.first (lowest S c)
    0<r ∧ HasDerivAt (actualMatterSlope S B) (-C*r^3) c ∧ -C*r^3<0 := by
  intro r C
  obtain ⟨G,_,D,S₁,S₂⟩ := actual_first_chart_data S B c hc.le hv hDist
  have P : 0<r := inv_pos.2 S₁
  refine ⟨P,?_,mul_neg_of_neg_of_pos (neg_lt_zero.2 S₂) (pow_pos P 3)⟩
  have L := (chart_slope_hasDerivAt S B.first (lowest S c) G D.ne').comp c
    (actual_matter_hasDerivAt S B c hc hv hDist)
  have J := L.inv S₁.ne'
  convert J using 1
  · rfl
  · change -C*((chartSlope S B.first (lowest S c))⁻¹)^3 =
      -(C * (chartSlope S B.first (lowest S c))⁻¹) / (chartSlope S B.first (lowest S c))^2
    field_simp [S₁.ne']

theorem actual_matter_slope_strictly_falls (S : SpectralPort ι) (B : BaseFirstTwo S)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    StrictAntiOn (actualMatterSlope S B) (Ici (0:ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro c C
    obtain ⟨G,_,D,Q,_⟩ := actual_first_chart_data S B c C hv hDist
    have A := (chart_slope_hasDerivAt S B.first (lowest S c) G D.ne').continuousAt
    have L := (lowest_lip_domain S).continuousOn c C
    exact (A.comp_continuousWithinAt L).inv₀ Q.ne'
  · intro c C
    rw [interior_Ici] at C
    have T := actual_rank_one_matter_curvature S B c C hv hDist
    rw [T.2.1.deriv]
    exact T.2.2

#print axioms load_chart_hasDerivAt
#print axioms actual_first_chart_data
#print axioms actual_rank_one_matter_curvature
#print axioms actual_matter_slope_strictly_falls

end
end SAQG.Full.Dynamics.Section31
