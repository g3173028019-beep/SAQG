import Gravity.Section09MovingMark
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1200
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
open MaterialLinearExpression
attribute [local irreducible] movingLaboratory movingU movingInv movingActualMark
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
namespace Site
variable {L : Site H} {q : H}

variable {O : Set H} {h : H → MaterialSmallMatrix} {m : H → ℝ}
attribute [local irreducible] Matrix.det actualMaterialMissingArray actualMaterialLocalMetricTest
  actualMaterialGeometricDisplacement actualMovingRegisteredW

theorem Domain.physical (u : L.Domain q) (i : Fin 4) :
    skewTraceless (targetVelocity L.F L.U L.I (L.d i) q).2 := by
  have k := actual_moving_body_tangent L.p (L.X q) (fderiv ℝ L.X q (L.d i)) u.chart.compact
  change skewTraceless (lieRate (movingU L.p ∘ L.X) (movingInv L.p ∘ L.X) (L.d i) q)
  unfold lieRate directionalRate
  have a := fderiv_comp q u.chart.compact.differentiableAt (u.sx.differentiableAt (by simp))
  have z := congrArg (fun f : H →L[ℝ] M3 => skewTraceless (movingInv L.p (L.X q) * f (L.d i))) a
  exact z.mpr k

theorem Domain.decoder_read (u : L.Domain q) (r : L.Regular q) (h : H → MaterialSmallMatrix) :
    targetVelocity (movingLaboratory L.p) (movingU L.p) (movingInv L.p)
      (L.offset h q) (L.X q) = L.V h q := by
  have phys : ∀ j, skewTraceless (L.N q j).2 :=
    fun j => original_native_correction_projection_keeps_physical_compact_factor L.p.κ
      (fun i => targetVelocity L.F L.U L.I (L.d i) q) (L.R q j) u.physical (u.phys j)
  have legal : skewTraceless (L.V h q).2 := by
    unfold V actualMaterialLocalMetricTest
    exact original_actual_geometric_displacement_is_physical L.p.κ L.F L.U L.I L.d L.N _ h q
      u.physical phys
  exact decoded_offset_lift_surjective L.p (L.X q) (L.V h q) u.chart.compact legal r.decoder

/-- A path in the product of immersions and axial changes. The immersion
moves by the registered correction. Before evaluating its metric we
precompose with the opposite coordinate displacement. The registered
mark sees the immersion alone. -/
def move (X W : H → MovingInput) (d : Fin 4 → H) (ξ : H → Fin 4 → ℝ)
    (z : ℝ × H) : MovingInput :=
  let x := materialAxialRetreat d ξ z.1 z.2
  X x + z.1 • W x

@[simp] theorem move_zero (X W : H → MovingInput) (d : Fin 4 → H) (ξ : H → Fin 4 → ℝ) (x : H) :
    move X W d ξ (0,x) = X x := by
  simp [move,materialAxialRetreat]

theorem move_deriv (X W : H → MovingInput) (d : Fin 4 → H) (ξ : H → Fin 4 → ℝ)
    (sx : DifferentiableAt ℝ X q) (sw : DifferentiableAt ℝ W q) :
    HasDerivAt (fun t => move X W d ξ (t,q))
      (W q - fderiv ℝ X q (materialAxialVelocity d ξ q)) 0 := by
  have a : HasDerivAt (fun t => materialAxialRetreat d ξ t q)
      (-(materialAxialVelocity d ξ q)) 0 := by
    simpa only [materialAxialRetreat,id_eq,one_smul] using
      ((hasDerivAt_id (0:ℝ)).smul_const (materialAxialVelocity d ξ q)).const_sub q
  have e : q = materialAxialRetreat d ξ 0 q := by simp [materialAxialRetreat]
  have h₁ := sx.hasFDerivAt.comp_hasDerivAt_of_eq 0 a e
  have h₂ := sw.hasFDerivAt.comp_hasDerivAt_of_eq 0 a e
  have j := h₁.fun_add ((hasDerivAt_id (0:ℝ)).smul h₂)
  simpa only [Function.comp_apply,show materialAxialRetreat d ξ 0 q = q from e.symm,
    map_neg,zero_smul,id_eq,one_smul,add_zero,zero_add,sub_eq_add_neg,add_comm] using! j

theorem move_smooth (X W : H → MovingInput) (d : Fin 4 → H) (ξ : H → Fin 4 → ℝ)
    (sx : ContDiffAt ℝ ∞ X q) (sw : ContDiffAt ℝ ∞ W q)
    (sξ : ∀ i,ContDiffAt ℝ ∞ (fun x=>ξ x i) q) :
    ContDiffAt ℝ ∞ (move X W d ξ) (0,q) := by
  let ρ := fun x : ℝ × H => materialAxialRetreat d ξ x.1 x.2
  have V : ContDiffAt ℝ ∞ (materialAxialVelocity d ξ) q :=
    ContDiffAt.sum (s:=Finset.univ) fun i _ => (sξ i).smul contDiffAt_const
  have vs : ContDiffAt ℝ ∞ (materialAxialVelocity d ξ ∘ (Prod.snd : ℝ × H → H)) (0,q) :=
    V.comp (0,q) contDiffAt_snd
  have a : ContDiffAt ℝ ∞ ρ (0,q) :=
    contDiffAt_snd.sub (contDiffAt_fst.smul vs)
  have z : ρ (0,q)=q := by simp [ρ,materialAxialRetreat]
  have a₁ : ContDiffAt ℝ ∞ X (ρ (0,q)) := z.symm ▸ sx
  have a₂ : ContDiffAt ℝ ∞ W (ρ (0,q)) := z.symm ▸ sw
  exact (a₁.comp (0,q) a).add (contDiffAt_fst.smul (a₂.comp (0,q) a))

def path (L : Site H) (h : H→MaterialSmallMatrix) (m : H→ℝ) :=
  move L.X (L.correction h m) L.d (L.shift h m)

theorem Valid.path_deriv (a : L.Valid O) (hh : ∀ x∈O, MaterialSmoothRows h x)
    (hm : ContDiffAt ℝ ∞ m q) (hq : q∈O) :
    HasDerivAt (fun t => L.path h m (t,q)) (L.offset h q) 0 := by
  have d := move_deriv L.X (L.correction h m) L.d (L.shift h m)
    ((a.2 q hq).1.sx.differentiableAt (by simp)) ((a.smCorrection hh hm hq).differentiableAt (by simp))
  have f : L.correction h m q - fderiv ℝ L.X q (materialAxialVelocity L.d (L.shift h m) q) =
      L.offset h q := by
    have v : L.axialPart h m q = fderiv ℝ L.X q (materialAxialVelocity L.d (L.shift h m) q) :=
      original_moving_native_axial_is_tangent L.p L.X L.d (L.deficit h m) q
    rw [←v]
    unfold correction actualMovingRegisteredW
    exact add_sub_cancel_right _ _
  rw [f] at d
  exact d

#print axioms Domain.decoder_read
#print axioms Valid.path_deriv

end Site
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9
end
