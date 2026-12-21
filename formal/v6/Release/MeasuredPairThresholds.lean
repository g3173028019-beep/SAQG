import Dynamics.LoadedBranchChart

/-! Each true ordered pair has a strictly moving Källén threshold.
These are derivatives of physical masses and projector weights, not
of a fitted label or analytically continued inverse spectrum. -/
namespace SAQG.Release.MeasuredPairThresholds
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LoadedBranches SAQG.Full.Dynamics.LoadedBranchChart
open SAQG.Full.Dynamics.LowestLoadedChart
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 950000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (S : SpectralPort ι) (hv : ∀ i, 0 < S.w i)
  (hd : Function.Injective (baseGap S))

def mass (i : ι) (c : ℝ) : ℝ := Real.sqrt (branch S hv hd i c)

def plusEdge (ij : ι×ι) (c : ℝ) : ℝ :=
  (mass S hv hd ij.1 c+mass S hv hd ij.2 c)^2

def minusEdge (ij : ι×ι) (c : ℝ) : ℝ :=
  (mass S hv hd ij.1 c-mass S hv hd ij.2 c)^2

def massSlope (i : ι) (c : ℝ) : ℝ :=
  projector S hv hd i c/(2*mass S hv hd i c)

def plusSlope (ij : ι×ι) (c : ℝ) : ℝ :=
  2*(mass S hv hd ij.1 c+mass S hv hd ij.2 c) *
    (massSlope S hv hd ij.1 c+massSlope S hv hd ij.2 c)

theorem physical_mass_pos (i : ι) {c : ℝ} (hc : 0 ≤ c) : 0 < mass S hv hd i c := by
  unfold mass
  rw [branch_eq S hv hd i hc]
  exact Real.sqrt_pos.mpr ((loadedPort S c hc).positive _)

theorem pair_edges_separated (ij : ι×ι) {c : ℝ} (hc : 0 ≤ c) :
    0 < plusEdge S hv hd ij c-minusEdge S hv hd ij c := by
  unfold plusEdge minusEdge
  nlinarith [mul_pos (physical_mass_pos S hv hd ij.1 hc) (physical_mass_pos S hv hd ij.2 hc)]

theorem mass_hasDerivAt (i : ι) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (mass S hv hd i) (massSlope S hv hd i c) c := by
  have hP : 0 < branch S hv hd i c := by
    rw [branch_eq S hv hd i hc.le]
    exact (loadedPort S c hc.le).positive _
  exact (branch_hasDerivAt S hv hd i c hc).sqrt hP.ne'

theorem mass_contDiffOn (i : ι) : ContDiffOn ℝ 3 (mass S hv hd i) (Ici 0) := by
  apply (show ContDiffOn ℝ 3 (branch S hv hd i) (Ici 0) from
    fun c hc => branch_contDiffWithinAt S hv hd i c hc).sqrt
  intro c hc
  rw [branch_eq S hv hd i hc]
  exact ((loadedPort S c hc).positive _).ne'

private theorem chartSlope_contDiffAt (i : ι) (t : ℝ)
    (ho : ∀ k ≠ i, t ≠ baseGap S k) (hn : chartDen S i t ≠ 0) :
    ContDiffAt ℝ 3 (chartSlope S i) t := by
  have hS : ContDiffAt ℝ 3 (regularSum S i) t := by
    unfold regularSum
    apply ContDiffAt.sum
    intro k hk
    exact contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id)
      (sub_ne_zero.mpr (ho k (Finset.mem_erase.mp hk).1).symm)
  have hR : ContDiffAt ℝ 3 (regularSlope S i) t := by
    unfold regularSlope
    apply ContDiffAt.sum
    intro k hk
    exact contDiffAt_const.div ((contDiffAt_const.sub contDiffAt_id).pow 2)
      (pow_ne_zero _ (sub_ne_zero.mpr (ho k (Finset.mem_erase.mp hk).1).symm))
  have hgap : ContDiffAt ℝ 3 (fun y => y-baseGap S i) t := contDiffAt_id.sub contDiffAt_const
  have hDen : ContDiffAt ℝ 3 (chartDen S i) t := contDiffAt_const.sub (hgap.mul hS)
  exact (contDiffAt_const.add ((hgap.pow 2).mul hR)).div (hDen.pow 2) (pow_ne_zero _ hn)

theorem projector_contDiffOn (i : ι) : ContDiffOn ℝ 3 (projector S hv hd i) (Ici 0) := by
  intro c hc
  let t := branch S hv hd i c
  have H (k : ι) (hk : k ≠ i) : t ≠ baseGap S k := by
    rcases (show 0 ≤ c from hc).eq_or_lt with he|he
    · dsimp [t]
      rw [← he,branch_zero]
      exact hd.ne hk.symm
    · exact sector_avoids S i (branch_in_sector S hv hd i he) k
  have hS := (chartSlope_contDiffAt S i t H (branch_chart_positive S hv hd i c hc).ne').comp_contDiffWithinAt c
    (branch_contDiffWithinAt S hv hd i c hc)
  have hNZ : chartSlope S i t ≠ 0 := by
    intro hz
    have hE := branch_inverse_slope S hv hd i c hc
    change (chartSlope S i t)⁻¹ = _ at hE
    rw [hz,inv_zero] at hE
    exact (projector_pos S hv hd i c hc).ne' hE.symm
  exact (hS.inv hNZ).congr
    (fun y hy => (branch_inverse_slope S hv hd i y hy).symm)
    (branch_inverse_slope S hv hd i c hc).symm

theorem minus_edge_contDiffOn (ij : ι×ι) :
    ContDiffOn ℝ 3 (minusEdge S hv hd ij) (Ici 0) :=
  ((mass_contDiffOn S hv hd ij.1).sub (mass_contDiffOn S hv hd ij.2)).pow 2

theorem plus_slope_contDiffOn (ij : ι×ι) :
    ContDiffOn ℝ 3 (plusSlope S hv hd ij) (Ici 0) := by
  have hM (i : ι) := mass_contDiffOn S hv hd i
  have hD (i : ι) : ContDiffOn ℝ 3 (massSlope S hv hd i) (Ici 0) :=
    (projector_contDiffOn S hv hd i).div ((contDiffOn_const (c := (2:ℝ))).mul (hM i))
      (fun c hc => (mul_pos (by norm_num) (physical_mass_pos S hv hd i hc)).ne')
  exact ((contDiffOn_const (c := (2:ℝ))).mul ((hM ij.1).add (hM ij.2))).mul ((hD ij.1).add (hD ij.2))

theorem pair_edge_hasDerivAt (ij : ι×ι) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (plusEdge S hv hd ij) (plusSlope S hv hd ij c) c := by
  have h := ((mass_hasDerivAt S hv hd ij.1 hc).add (mass_hasDerivAt S hv hd ij.2 hc)).pow 2
  convert h using 1
  · rfl
  · norm_num [plusSlope,Pi.add_apply]

theorem pair_edge_slope_pos (ij : ι×ι) {c : ℝ} (hc : 0 ≤ c) :
    0 < plusSlope S hv hd ij c := by
  have hP (i : ι) : 0 < massSlope S hv hd i c :=
    div_pos (projector_pos S hv hd i c hc) (by positivity [physical_mass_pos S hv hd i hc])
  unfold plusSlope
  positivity [physical_mass_pos S hv hd ij.1 hc,physical_mass_pos S hv hd ij.2 hc,hP ij.1,hP ij.2]

theorem pair_edge_contDiffOn (ij : ι×ι) :
    ContDiffOn ℝ 3 (plusEdge S hv hd ij) (Ici 0) := by
  exact ((mass_contDiffOn S hv hd ij.1).add (mass_contDiffOn S hv hd ij.2)).pow 2

theorem pair_edge_strictMono (ij : ι×ι) :
    StrictMonoOn (plusEdge S hv hd ij) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (pair_edge_contDiffOn S hv hd ij).continuousOn
  intro c hc
  rw [interior_Ici] at hc
  rw [(pair_edge_hasDerivAt S hv hd ij hc).deriv]
  exact pair_edge_slope_pos S hv hd ij hc.le

#print axioms projector_contDiffOn
#print axioms plus_slope_contDiffOn
#print axioms pair_edges_separated
#print axioms pair_edge_hasDerivAt
#print axioms pair_edge_slope_pos
#print axioms pair_edge_contDiffOn
#print axioms pair_edge_strictMono

end
end SAQG.Release.MeasuredPairThresholds
