import Dynamics.MovingShearGapChart
import Mathlib.Analysis.SpecificLimits.Basic

/-! Positive convergent geometric expansions of the actual recentered
secular inverse on the physical opening interval. These support the
same lowest-branch expansion used for the source's power-series proof;
the certified strict observable itself uses a finite-order inequality. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Release.MeasuredFirstBranch
open SAQG.Release.FirstBandContactMeasure
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Full.Dynamics.MovingShearCentred SAQG.Full.Dynamics.MovingShearGapChart
open Set
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The inner coefficients are the same physical higher-channel
projectors on the measured centered spectrum, not arbitrary residues. -/
theorem original_centred_higher_geometric (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x h : ℝ) (hx : 0≤x) (H : 0≤h) (G : h<gapAt S B x hx)
    (i : ι) (I : i≠firstIndex S x hx) :
    let g := (loadedPort S x hx).mass i-lowest S x
    let p := (loadedPort S x hx).p i
    (∀ n : ℕ, 0≤p/g*(h/g)^n) ∧
      HasSum (fun n : ℕ=>p/g*(h/g)^n) (p/(g-h)) := by
  intro g p
  have delta : 0<g-h := return_denom_pos S B x hx G i I
  have gap : 0<g := by linarith
  have p0 : 0≤p := (loadedPort S x hx).p_nonneg i
  have R0 : 0≤h/g := div_nonneg H gap.le
  have R1 : h/g<1 := (div_lt_one gap).2 (sub_pos.1 delta)
  refine ⟨fun n=>mul_nonneg (div_nonneg p0 gap.le) (pow_nonneg R0 n),?_⟩
  have P := (hasSum_geometric_of_lt_one R0 R1).mul_left (p/g)
  have E : p/g * (1-h/g)⁻¹=p/(g-h) := by
    rw [show 1-h/g=(g-h)/g by field_simp [gap.ne']]
    field_simp [gap.ne', delta.ne']
  simpa only [E] using P

/-- The original positive proper load increment itself is the sum of
the positive outer geometric expansion at every first-window offset.
The first two analytic operations use absolutely summable positive
geometric series, rather than formally regrouping a divergent one. -/
theorem original_centred_inverse_positive_geometric
    (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x τ : ℝ) (hx : 0≤x) (T : 0<τ) (hv : ∀ i,0<S.w i)
    (hd : Function.Injective (baseGap S))
    (W : lowest S (x+τ)-lowest S x<gapAt S B x hx) :
    let h := lowest S (x+τ)-lowest S x
    let q := chartWeight S B x
    let α := h*higherReturn S x hx h/q
    0<α ∧ α<1 ∧ (∀ n : ℕ,0<(h/q)*α^n) ∧ HasSum (fun n : ℕ=>(h/q)*α^n) τ := by
  intro h q α
  have HT : x+τ∈Ici (0:ℝ) := add_nonneg hx T.le
  have HH : 0<h := sub_pos.2 (lowest_strictMonoOn S B hv hd hx HT (by linarith))
  have Q : 0<q := actual_first_projector_pos S B x hx hv hd
  have HP := (original_return_positive S B x hx hv hd W).1
  have HY := (original_return_positive S B x hx hv hd W).2
  have R := original_rank_one_opening_data S B x τ hx T hv hd W
  have CP : 0 < q+h^2*higherReturnSlope S x hx h :=
    add_pos_of_pos_of_nonneg Q (mul_nonneg (sq_nonneg _) HY)
  have AP := R.2.2.2.1
  change 0<(q-h*higherReturn S x hx h)/(q+h^2*higherReturnSlope S x hx h) at AP
  have N : 0<q-h*higherReturn S x hx h :=
    (div_pos_iff.mp AP).elim And.left (fun K=>(CP.not_gt K.2).elim)
  have α₀ : 0<α := div_pos (mul_pos HH HP) Q
  have α₁ : α<1 := (div_lt_one Q).2 (by linarith only [N])
  refine ⟨α₀,α₁,fun n=>mul_pos (div_pos HH Q) (pow_pos α₀ n),?_⟩
  have P := (hasSum_geometric_of_lt_one α₀.le α₁).mul_left (h/q)
  have E : h/q*(1-α)⁻¹=τ := by
    rw [show 1-α=(q-h*higherReturn S x hx h)/q by unfold α; field_simp [Q.ne']]
    have Inv : τ=h/(q-h*higherReturn S x hx h) := R.1
    calc
      _ = h/(q-h*higherReturn S x hx h) := by field_simp [Q.ne',N.ne']
      _ = τ := Inv.symm
  simpa only [E] using P

#print axioms original_centred_higher_geometric
#print axioms original_centred_inverse_positive_geometric
end
end SAQG.Full.Dynamics.Section31
