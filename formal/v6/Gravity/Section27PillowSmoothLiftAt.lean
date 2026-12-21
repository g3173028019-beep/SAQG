import Gravity.Section27PillowCoverDistances

/-! Transfer of joint smoothness from an actual native chart to an
ordinary normalized periodic lift, including arbitrary other
representatives of the same two-sheet orbit. No input smoothness
upstairs is assumed. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Filter Function AddCircle
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1050000

theorem pillow_wrap_neg (x : Plane) : wrap (-x)= -wrap x := by
  funext i
  change ((-(x i):ℝ) : UnitAddCircle) = -((x i : ℝ) : UnitAddCircle)
  exact AddCircle.coe_neg (p:=1)

theorem pillow_wrap_add_lattice (x : Plane) (k : Wave) :
    wrap (x+lattice k)=wrap x := by
  funext i
  change ((x i+(k i:ℝ)):UnitAddCircle)=((x i:ℝ):UnitAddCircle)
  have Z : ((k i:ℝ):UnitAddCircle)=0 := by
    apply (QuotientAddGroup.eq_zero_iff _).2
    rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨k i,by simp [zsmul_eq_mul]⟩
  rw [Z,add_zero]

theorem pillow_wrap_lattice_orbit (x y : Plane) (E : wrap x=wrap y) :
    ∃ k : Wave, x=y+lattice k := by
  have H (i : Fin 2) : ∃ k : ℤ, x i=y i+(k:ℝ) := by
    have Q : ((x i:ℝ):UnitAddCircle)=((y i:ℝ):UnitAddCircle) := congrFun E i
    have D : (((x i-y i):ℝ):UnitAddCircle)=0 := by
      rw [sub_eq_add_neg,AddCircle.coe_add,AddCircle.coe_neg,Q,add_neg_cancel]
    have M := (QuotientAddGroup.eq_zero_iff _).1 D
    rw [AddSubgroup.mem_zmultiples_iff] at M
    obtain ⟨k,K⟩ := M
    refine ⟨k,?_⟩
    change k • (1:ℝ)=x i-y i at K
    rw [zsmul_eq_mul,mul_one] at K
    linarith
  choose k K using H
  exact ⟨k,funext K⟩

def physicalPeriodicReadout (P : ℝ×FourCoreScreen→ℝ) (p : ℝ×Plane) : ℝ :=
  P (p.1,actualPillowPhysicalCover (wrap p.2))

theorem physical_periodic_readout_deck_shift (P : ℝ×FourCoreScreen→ℝ) (t : ℝ)
    (x : Plane) (k : Wave) :
    physicalPeriodicReadout P (t,x+lattice k)=physicalPeriodicReadout P (t,x) := by
  unfold physicalPeriodicReadout
  rw [pillow_wrap_add_lattice]

theorem physical_periodic_readout_deck_even (P : ℝ×FourCoreScreen→ℝ) (t : ℝ) (x : Plane) :
    physicalPeriodicReadout P (t,-x)=physicalPeriodicReadout P (t,x) := by
  unfold physicalPeriodicReadout
  rw [pillow_wrap_neg,(actual_pillow_physical_cover_fibres (wrap x) (-(wrap x))).2 (Or.inr rfl)]

theorem actual_periodic_physical_readout_smooth_other_representative
    (P : ℝ×FourCoreScreen→ℝ) (t : ℝ) (x y : Plane)
    (E : actualPillowPhysicalCover (wrap x)=actualPillowPhysicalCover (wrap y))
    (C : ContDiffAt ℝ ∞ (physicalPeriodicReadout P) (t,y)) :
    ContDiffAt ℝ ∞ (physicalPeriodicReadout P) (t,x) := by
  have H := (actual_pillow_physical_cover_fibres (wrap y) (wrap x)).1 E.symm
  rcases H with H|H
  · obtain ⟨k,K⟩ := pillow_wrap_lattice_orbit x y H
    let q : ℝ×Plane→ℝ×Plane := fun p=>(p.1,p.2-lattice k)
    have D : ContDiff ℝ ∞ q := contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
    have T : q (t,x)=(t,y) := by simp [q,K]
    have J : ContDiffAt ℝ ∞ (physicalPeriodicReadout P) (q (t,x)) := by rwa [T]
    have R : physicalPeriodicReadout P ∘ q = physicalPeriodicReadout P := by
      funext p
      change physicalPeriodicReadout P (p.1,p.2-lattice k)=physicalPeriodicReadout P p
      have B := physical_periodic_readout_deck_shift P p.1 (p.2-lattice k) k
      rw [sub_add_cancel] at B
      exact B.symm
    simpa only [R] using J.comp (t,x) D.contDiffAt
  · rw [←pillow_wrap_neg] at H
    obtain ⟨k,K⟩ := pillow_wrap_lattice_orbit x (-y) H
    let q : ℝ×Plane→ℝ×Plane := fun p=>(p.1,-(p.2-lattice k))
    have D : ContDiff ℝ ∞ q := contDiff_fst.prodMk (contDiff_snd.sub contDiff_const).neg
    have T : q (t,x)=(t,y) := by simp [q,K]
    have J : ContDiffAt ℝ ∞ (physicalPeriodicReadout P) (q (t,x)) := by rwa [T]
    have R : physicalPeriodicReadout P ∘ q = physicalPeriodicReadout P := by
      funext p
      change physicalPeriodicReadout P (p.1,-(p.2-lattice k))=physicalPeriodicReadout P p
      rw [physical_periodic_readout_deck_even]
      have B := physical_periodic_readout_deck_shift P p.1 (p.2-lattice k) k
      rw [sub_add_cancel] at B
      exact B.symm
    simpa only [R] using J.comp (t,x) D.contDiffAt

/-- The given native chart covers a neighbourhood below a regular
affine parameterization of the lifted domain. The physical function
can be arbitrary; its smoothness is tested on the original chart,
not assumed on the normalized torus. -/
theorem actual_periodic_physical_readout_smooth_from_local_chart
    (P : ℝ×FourCoreScreen→ℝ) (f : ℂ→FourCoreScreen) (m : ℂ→Plane) (g : Plane→ℂ)
    (t : ℝ) (z : ℂ) (y : Plane) (G : g y=z)
    (K : ContDiffAt ℝ ∞ g y)
    (L : m ∘ g =ᶠ[𝓝 y] id)
    (E : ∀ᶠ s in 𝓝 z, actualPillowPhysicalCover (wrap (m s))=f s)
    (C : ContDiffAt ℝ ∞ (fun a : ℝ × ℂ=>P (a.1,f a.2)) (t,z)) :
    ContDiffAt ℝ ∞ (physicalPeriodicReadout P) (t,y) := by
  let q : ℝ×Plane→ℝ × ℂ := fun a=>(a.1,g a.2)
  have D : ContDiffAt ℝ ∞ q (t,y) :=
    contDiff_fst.contDiffAt.prodMk (K.comp (t,y) contDiff_snd.contDiffAt)
  have W : q (t,y)=(t,z) := Prod.ext rfl G
  have C₀ : ContDiffAt ℝ ∞ (fun a : ℝ × ℂ=>P (a.1,f a.2)) (q (t,y)) := by rwa [W]
  apply (C₀.comp (t,y) D).congr_of_eventuallyEq
  have S : Tendsto g (𝓝 y) (𝓝 z) := by
    have V := K.continuousAt.tendsto
    rwa [G] at V
  have T : Tendsto (Prod.snd : ℝ×Plane→Plane) (𝓝 (t,y)) (𝓝 y) :=
    continuous_snd.continuousAt.tendsto
  have M := (S.eventually E).and L
  filter_upwards [T.eventually M] with a A
  have B : m (g a.2)=a.2 := A.2
  change P (a.1,actualPillowPhysicalCover (wrap a.2))=P (a.1,f (g a.2))
  exact congrArg (fun p=>P (a.1,p)) ((congrArg (fun y=>actualPillowPhysicalCover (wrap y)) B.symm).trans A.1)

#print axioms pillow_wrap_lattice_orbit
#print axioms physical_periodic_readout_deck_shift
#print axioms physical_periodic_readout_deck_even
#print axioms actual_periodic_physical_readout_smooth_other_representative
#print axioms actual_periodic_physical_readout_smooth_from_local_chart
end
end SAQG.Full.Gravity.ProductScreen

