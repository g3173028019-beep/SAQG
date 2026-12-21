import Dynamics.Section31OriginalShape
import Dynamics.Section31SecularPositiveSeries

/-! The positive nested secular expansion converges to the actual
inverse load at every nonzero squared-mass argument integrated over
the original first band. No fixed arbitrary radius is assumed. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Release.MeasuredFirstBranch SAQG.Release.FirstBandContactMeasure
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Full.Dynamics.MovingShearCentred SAQG.Full.Dynamics.MovingShearGapChart
open Set Filter
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Convergence of the true nested positive expansion throughout all
physical inverse-load arguments in the original fixed first window. -/
theorem original_nested_inverse_converges_in_full_first_window
    (S : SpectralPort ι) (B : BaseFirstTwo S) (x a b s h : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hv : ∀ i,0<S.w i)
    (hd : Function.Injective (baseGap S))
    (H : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b hx))
    (Y : h∈Ioc (0:ℝ) (s/4-lowest S x)) :
    let q := chartWeight S B x
    let α := h*higherReturn S x hx h/q
    let A := physicalLoadInverse S B (lowest S x+h)-x
    (0<α ∧ α<1 ∧ (∀ n : ℕ,0<(h/q)*α^n) ∧ HasSum (fun n : ℕ=>(h/q)*α^n) A) ∧
      ∀ i≠firstIndex S x hx,
        let g := (loadedPort S x hx).mass i-lowest S x
        let p := (loadedPort S x hx).p i
        HasSum (fun n : ℕ=>p/g*(h/g)^n) (p/(g-h)) := by
  intro q α A
  obtain ⟨_,Bound,Gap⟩ := physical_first_window_width_bounds S B x a b s hx H
  have hA : h<lowest S (x+min a b)-lowest S x := Y.2.trans_lt Bound
  have hG : h<gapAt S B x hx := Y.2.trans_lt Gap
  have L : lowest S x+h∈Icc (lowest S x) (lowest S (x+min a b)) :=
    ⟨by linarith [Y.1], by linarith only [hA]⟩
  obtain ⟨c,C,E,E',_⟩ := original_first_chart_mass_lifts S B x (min a b) hx (lt_min ha hb) hv hd L
  have xs : x<c := by
    apply lt_of_le_of_ne C.1
    intro F
    have E₀ : lowest S x=lowest S x+h := (congrArg (lowest S) F).trans E
    have hh : lowest S x<lowest S x+h := lt_add_of_pos_right _ Y.1
    exact hh.ne E₀
  have J : 0<c-x := sub_pos.2 xs
  have K : x+(c-x)=c := by ring
  have W : lowest S (x+(c-x))-lowest S x = h := by rw [K,E]; ring
  have WG : lowest S (x+(c-x))-lowest S x < gapAt S B x hx := by rw [W]; exact hG
  have P := original_centred_inverse_positive_geometric S B x (c-x) hx J hv hd WG
  change 0<(lowest S (x+(c-x))-lowest S x)*higherReturn S x hx (lowest S (x+(c-x))-lowest S x)/q ∧
    (lowest S (x+(c-x))-lowest S x)*higherReturn S x hx (lowest S (x+(c-x))-lowest S x)/q<1 ∧ _ at P
  rw [W] at P
  refine ⟨?_,fun i I=>(original_centred_higher_geometric S B x h hx Y.1.le hG i I).2⟩
  -- The preceding HasSum is for the same positive proper load c-x.
  simpa only [A,E'] using P

#print axioms original_nested_inverse_converges_in_full_first_window
end
end SAQG.Full.Dynamics.Section31
