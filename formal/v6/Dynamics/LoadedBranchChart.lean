import Dynamics.LoadedBranches

/-! Smooth physical scalar coordinates for every actual finite rank-one
branch, including the right-hand physical limit at zero. A local inverse
of the cleared rational pole is enough; there is no smooth eigenframe. -/
namespace SAQG.Full.Dynamics.LoadedBranchChart
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Full.Dynamics.LoadedBranches Matrix Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1700000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (S : SpectralPort ι) (hv : ∀ i, 0 < S.w i)
  (hd : Function.Injective (baseGap S)) (j : ι)

private theorem secular_split (S : SpectralPort ι) (j : ι) (t : ℝ) :
    secular S t = regularSum S j t+S.w j/(baseGap S j-t) := by
  unfold secular regularSum
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm

private theorem slope_split (S : SpectralPort ι) (j : ι) (t : ℝ) :
    secularSlope S t = regularSlope S j t+S.w j/(baseGap S j-t)^2 := by
  unfold secularSlope regularSlope
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm

private theorem regularSum_hasDerivAt (S : SpectralPort ι) (j : ι) (t : ℝ)
    (h : ∀ i, i ≠ j → t ≠ baseGap S i) :
    HasDerivAt (regularSum S j) (regularSlope S j t) t := by
  unfold regularSum regularSlope
  apply HasDerivAt.fun_sum
  intro i hi
  have hn : baseGap S i-t ≠ 0 := sub_ne_zero.mpr (h i (Finset.mem_erase.mp hi).1).symm
  have H := (hasDerivAt_const t (S.w i)).div ((hasDerivAt_id t).const_sub (baseGap S i)) hn
  change HasDerivAt ((fun _ : ℝ => S.w i) / fun y => baseGap S i-id y)
      (S.w i/(baseGap S i-t)^2) t
  simpa only [id_eq,zero_mul,mul_neg_one,zero_sub,neg_neg] using H

private theorem regularSum_smooth (S : SpectralPort ι) (j : ι) (t : ℝ)
    (h : ∀ i, i ≠ j → t ≠ baseGap S i) : ContDiffAt ℝ 3 (regularSum S j) t := by
  unfold regularSum
  apply ContDiffAt.sum
  intro i hi
  have hn : baseGap S i-t ≠ 0 := sub_ne_zero.mpr (h i (Finset.mem_erase.mp hi).1).symm
  exact contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) hn

private theorem chart_hasDerivAt (S : SpectralPort ι) (j : ι) (t : ℝ)
    (h : ∀ i, i ≠ j → t ≠ baseGap S i) (hn : chartDen S j t ≠ 0) :
    HasDerivAt (loadChart S j) (chartSlope S j t) t := by
  have hN := (hasDerivAt_id t).sub_const (baseGap S j)
  have hD := (hN.mul (regularSum_hasDerivAt S j t h)).const_sub (S.w j)
  have hQ := hN.div hD hn
  convert hQ using 1
  · rfl
  · unfold chartSlope chartDen
    simp only [id_eq,Pi.mul_apply]
    ring

private theorem chart_smooth (S : SpectralPort ι) (j : ι) (t : ℝ)
    (h : ∀ i, i ≠ j → t ≠ baseGap S i) (hn : chartDen S j t ≠ 0) :
    ContDiffAt ℝ 3 (loadChart S j) t := by
  have hN : ContDiffAt ℝ 3 (fun y : ℝ => y-baseGap S j) t :=
    contDiffAt_id.sub contDiffAt_const
  exact hN.div (contDiffAt_const.sub (hN.mul (regularSum_smooth S j t h))) hn

private theorem chart_mul (c t : ℝ) (hc : 0 < c)
    (hn : t ≠ baseGap S j) (hG : secular S t = -c⁻¹) :
    c*chartDen S j t = t-baseGap S j := by
  rw [secular_split S j t] at hG
  have hE := congrArg (fun v : ℝ => (c*(baseGap S j-t))*v) hG
  field_simp [hc.ne',sub_ne_zero.mpr hn.symm] at hE
  unfold chartDen
  nlinarith

private theorem chart_recovers_secular (c t : ℝ) (hc : 0 < c)
    (hn : t ≠ baseGap S j) (h : c*chartDen S j t = t-baseGap S j) :
    secular S t = -c⁻¹ := by
  rw [secular_split S j t]
  unfold chartDen at h
  field_simp [hc.ne',sub_ne_zero.mpr hn.symm]
  nlinarith

theorem branch_chart_positive (c : ℝ) (hc : 0 ≤ c) :
    0 < chartDen S j (branch S hv hd j c) := by
  rcases hc.eq_or_lt with he|he
  · subst c
    rw [branch_zero]
    simpa [chartDen] using hv j
  · have hB := branch_in_sector S hv hd j he
    have hE := chart_mul S j c _ he (sector_avoids S j hB j) (branch_secular S hv hd j he)
    exact pos_of_mul_pos_right (hE ▸ sub_pos.mpr hB.1) he.le

theorem chart_branch_id (c : ℝ) (hc : 0 ≤ c) :
    loadChart S j (branch S hv hd j c) = c := by
  rcases hc.eq_or_lt with he|he
  · subst c
    simp [branch_zero,loadChart]
  · have hB := branch_in_sector S hv hd j he
    apply (div_eq_iff (branch_chart_positive S hv hd j c hc).ne').2
    exact (chart_mul S j c _ he (sector_avoids S j hB j) (branch_secular S hv hd j he)).symm

private theorem chart_other_avoids (c : ℝ) (hc : 0 ≤ c) :
    ∀ k, k ≠ j → branch S hv hd j c ≠ baseGap S k := by
  intro k hk
  rcases hc.eq_or_lt with he|he
  · subst c
    rw [branch_zero]
    exact hd.ne hk.symm
  · exact sector_avoids S j (branch_in_sector S hv hd j he) k

private theorem chart_slope_positive (c : ℝ) (hc : 0 ≤ c) :
    0 < chartSlope S j (branch S hv hd j c) := by
  have hR : 0 ≤ regularSlope S j (branch S hv hd j c) :=
    Finset.sum_nonneg fun i _ => div_nonneg (S.w_nonneg i) (sq_nonneg _)
  unfold chartSlope
  exact div_pos (add_pos_of_pos_of_nonneg (hv j) (mul_nonneg (sq_nonneg _) hR))
    (sq_pos_of_ne_zero (branch_chart_positive S hv hd j c hc).ne')

theorem projector_zero : projector S hv hd j 0 = S.w j := by
  rw [projector_eq S hv hd j le_rfl,physicalLabels,dite_eq_right (lt_irrefl _)]
  let i := zeroLabels S hd j
  let u := eigenVec S 0 le_rfl i
  let e := spectralColumn S
  have ht : (loadedPort S 0 le_rfl).mass i = baseGap S j := labelled_zero_mass S hd j
  have hZero (k : ι) (hk : k ≠ j) : u k = 0 := by
    have h := loaded_coordinate_equation S 0 le_rfl i k
    rw [ht,neg_zero,zero_mul,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hd.ne hk))
  have hNorm := eigenVec_orthogonal S 0 le_rfl i i
  have hSum : (u ⬝ᵥ u) = u j*u j := by
    unfold dotProduct
    apply Finset.sum_eq_single j
    · exact fun k _ hk => by simp [hZero k hk]
    · simp
  have hu1 : u j^2 = 1 := by
    change u ⬝ᵥ u = _ at hNorm
    rw [hSum,ite_eq_left rfl] at hNorm
    simpa [pow_two] using hNorm
  have hEU : e ⬝ᵥ u = e j*u j := by
    unfold dotProduct
    apply Finset.sum_eq_single j
    · exact fun k _ hk => by simp [hZero k hk]
    · simp
  rw [loaded_weight_overlap]
  change (e ⬝ᵥ u)^2 = _
  rw [hEU,mul_pow,hu1,mul_one,spectralColumn_sq]

theorem branch_inverse_slope (c : ℝ) (hc : 0 ≤ c) :
    (chartSlope S j (branch S hv hd j c))⁻¹ = projector S hv hd j c := by
  rcases hc.eq_or_lt with he|he
  · subst c
    rw [projector_zero,branch_zero]
    unfold chartSlope chartDen
    simp only [sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_mul,add_zero,sub_zero]
    field_simp [(hv j).ne']
  · let t := branch S hv hd j c
    have hB := branch_in_sector S hv hd j he
    have hn : t-baseGap S j ≠ 0 := (sub_pos.mpr hB.1).ne'
    have hn' : baseGap S j-t ≠ 0 := sub_ne_zero.mpr (sector_avoids S j hB j).symm
    have hD : chartDen S j t = (t-baseGap S j)/c := by
      apply (eq_div_iff he.ne').2
      rw [mul_comm]
      exact chart_mul S j c t he (sector_avoids S j hB j) (branch_secular S hv hd j he)
    have hS : chartSlope S j t = c^2*secularSlope S t := by
      unfold chartSlope
      rw [hD,slope_split S j t]
      field_simp [hn,hn',he.ne']
      ring
    change (chartSlope S j t)⁻¹ = _
    rw [hS,projector_eq S hv hd j hc]
    dsimp only [t]
    rw [branch_eq S hv hd j hc]
    exact (loaded_weight_secular S c he hv hd _).symm

/-- Every actual labelled squared eigenvalue has a C³ chart throughout
the physical half-line. At zero this means a smooth right extension.
The derivative is the actual measured projector weight, not a fitted
function or the derivative of a chosen eigenframe. -/
theorem physical_branch_local_chart (c : ℝ) (hc : 0 ≤ c) :
    ∃ f : ℝ → ℝ, ContDiffAt ℝ 3 f c ∧ f =ᶠ[𝓝[Ici 0] c] branch S hv hd j ∧
      HasDerivAt f (projector S hv hd j c) c := by
  let t := branch S hv hd j c
  let q := chartSlope S j t
  let g := loadChart S j
  have hP : q ≠ 0 := (chart_slope_positive S hv hd j c hc).ne'
  have hC := chart_smooth S j t (chart_other_avoids S hv hd j c hc)
    (branch_chart_positive S hv hd j c hc).ne'
  have hD := chart_hasDerivAt S j t (chart_other_avoids S hv hd j c hc)
    (branch_chart_positive S hv hd j c hc).ne'
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 q hP)
  have hA : HasFDerivAt g (A : ℝ →L[ℝ] ℝ) t := hD.hasFDerivAt_equiv hP
  have h₃ : (3 : WithTop ENat) ≠ 0 := by norm_num
  let f := hC.localInverse hA h₃
  have hStrict : HasStrictDerivAt g q t := hC.hasStrictDerivAt hD h₃
  have hgt : g t = c := chart_branch_id S hv hd j c hc
  have hSmooth := hC.to_localInverse hA h₃
  change ContDiffAt ℝ 3 f (g t) at hSmooth
  rw [hgt] at hSmooth
  have hF := hStrict.to_localInverse hP
  change HasStrictDerivAt f q⁻¹ (g t) at hF
  rw [hgt,branch_inverse_slope S hv hd j c hc] at hF
  have hTf : Tendsto f (𝓝 c) (𝓝 t) := by
    have h := (hStrict.hasStrictFDerivAt_equiv hP).localInverse_tendsto
    change Tendsto f (𝓝 (g t)) (𝓝 t) at h
    rwa [hgt] at h
  have hRight := hStrict.eventually_right_inverse hP
  change ∀ᶠ y in 𝓝 (g t), g (f y) = y at hRight
  rw [hgt] at hRight
  have hDenCont : ContinuousAt (chartDen S j) t := by
    exact (contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).mul
      (regularSum_smooth S j t (chart_other_avoids S hv hd j c hc)))).continuousAt
  have hDen : ∀ᶠ y in 𝓝 c, 0 < chartDen S j (f y) :=
    (hDenCont.tendsto.comp hTf).eventually (Ioi_mem_nhds (branch_chart_positive S hv hd j c hc))
  have hUpper : ∀ᶠ y in 𝓝 c, ∀ k, baseGap S j < baseGap S k → f y < baseGap S k := by
    apply eventually_all.mpr
    intro k
    by_cases hk : baseGap S j < baseGap S k
    · have ht : t < baseGap S k := by
        rcases hc.eq_or_lt with he|he
        · change branch S hv hd j c < baseGap S k
          rwa [← he,branch_zero]
        · exact (branch_in_sector S hv hd j he).2 k hk
      exact (hTf.eventually (Iio_mem_nhds ht)).mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ h => (hk h).elim
  refine ⟨f,hSmooth,?_,hF.hasDerivAt⟩
  have hE : ∀ᶠ y : ℝ in 𝓝[Ici 0] c, g (f y) = y ∧ 0 < chartDen S j (f y) ∧
      (∀ k, baseGap S j < baseGap S k → f y < baseGap S k) :=
    (hRight.and (hDen.and hUpper)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hE,self_mem_nhdsWithin] with y hy hy0
  obtain ⟨hR,hPos,hUp⟩ := hy
  change loadChart S j (f y) = y at hR
  unfold loadChart at hR
  have hM := (div_eq_iff hPos.ne').1 hR
  rcases (show 0 ≤ y from hy0).eq_or_lt with he|he
  · subst y
    rw [branch_zero]
    linarith
  · have hB : f y ∈ BareSector S j :=
      ⟨by linarith [mul_pos he hPos],hUp⟩
    exact branch_spec S hv hd j he hB
      (chart_recovers_secular S j y (f y) he (sector_avoids S j hB j) hM.symm)

theorem branch_contDiffWithinAt (c : ℝ) (hc : 0 ≤ c) :
    ContDiffWithinAt ℝ 3 (branch S hv hd j) (Ici 0) c := by
  obtain ⟨f,hf,he,_⟩ := physical_branch_local_chart S hv hd j c hc
  exact hf.contDiffWithinAt.congr_of_eventuallyEq_of_mem he.symm hc

theorem branch_hasDerivAt (c : ℝ) (hc : 0 < c) :
    HasDerivAt (branch S hv hd j) (projector S hv hd j c) c := by
  obtain ⟨f,_,he,hD⟩ := physical_branch_local_chart S hv hd j c hc.le
  have hF : Ici (0:ℝ) ∈ 𝓝 c := mem_of_superset (Ioi_mem_nhds hc) Ioi_subset_Ici_self
  rw [nhdsWithin_eq_nhds.2 hF] at he
  exact hD.congr_of_eventuallyEq he.symm

theorem projector_pos (c : ℝ) (hc : 0 ≤ c) : 0 < projector S hv hd j c := by
  rw [← branch_inverse_slope S hv hd j c hc]
  exact inv_pos.mpr (chart_slope_positive S hv hd j c hc)

#print axioms projector_zero
#print axioms physical_branch_local_chart
#print axioms branch_contDiffWithinAt
#print axioms branch_hasDerivAt
#print axioms projector_pos

end
end SAQG.Full.Dynamics.LoadedBranchChart
