import Causal.Section12NativeShiftedGram
/-! Actual eleven-independent-length path derivatives and their physical
columns on a tilted registered segment, before the stationary solve. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12
noncomputable section
set_option maxHeartbeats 600000
local notation "Bᵣ" => middleMetricLinear
def signedLead (d : NorthLengthVariation) (D : ℝ) (i : Link) :=
  -(poleApexOf (referenceVaried d) (.shell i) .new)/D

theorem eleven_independent_gram_jets (d v : NorthLengthVariation) (D : ℝ) (p : D≠0)
    (Ds : referenceVaried d .old .new=D^2) (i j : Link) :
    registeredPoleSlope d v i j =
    v 0*symdyad (signedLead d D) (shiftedTip D (signedLead d D)) i j/D^2+
      symdyad (fun l => v (oldLengthSlot l)) (shiftedTip D (signedLead d D)) i j/D-
      symdyad (fun l => v (newLengthSlot l)) (signedLead d D) i j/D := by
  have sym (l : Link) : poleApexOf (referenceVaried d) .new (.shell l) =
    poleApexOf (referenceVaried d) (.shell l) .new := by
    unfold poleApexOf;rw [referenceLength_symm d .new (.shell l)];ring
  unfold registeredPoleSlope
  simp only [poleApexSlope,northLengthChange,sub_zero,sym,Ds,signedLead,shiftedTip,symdyad]
  field_simp;ring

def physCol (h b p : ℝ) (i : Link) :=
  Real.sqrt (lineA b)*p - Bᵣ (lineVel b) (lineShifted h i)/Real.sqrt (lineA b)
def physD (b x y : ℝ) := Real.sqrt (lineA b)*(y-x)

private theorem apex_measure (x y h b : ℝ) (i : Link) :
  poleApexOf (referenceVaried (lateralLineRegistration x y h b)) (.shell i) .new =
    (y-x)*(Bᵣ (lineVel b) (lineShifted h i)-x*lineA b) := by
  unfold poleApexOf lateralLineRegistration
  simp only [actual_lateral_length_read]
  change (lateralSquared x y (h+b*x) (h+b*y) .old (.shell i)+
    lateralSquared x y (h+b*x) (h+b*y) .old .new-
    lateralSquared x y (h+b*x) (h+b*y) (.shell i) .new)/2=_
  unfold lineA lineShifted lineVel northAxis lateralSquared lateralPoint heightDifference middleMetricLinear
  simp only [LinearMap.coe_mk,AddHom.coe_mk,referenceMetric,obliqueEuclidean,referenceTiltForm,
    Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem native_gram_col {x y h b : ℝ} (W : x<y) (A : 0<lineA b) :
    signedLead (lateralLineRegistration x y h b) (physD b x y)=physCol h b x ∧
    shiftedTip (physD b x y) (physCol h b x)=physCol h b y := by
  have sq := Real.sq_sqrt A.le
  have r := (Real.sqrt_pos.mpr A).ne'
  constructor
  · funext i
    unfold signedLead physCol physD
    rw [apex_measure]
    field_simp [(sub_pos.mpr W).ne',r];ring_nf;rw [sq]
  · funext i;unfold shiftedTip physD physCol;ring

theorem native_pole_slope_from_columns {x y h b : ℝ} (W : x<y) (A : 0<lineA b)
    (v : NorthLengthVariation) (i j : Link) :
    let D := physD b x y
    registeredPoleSlope (lateralLineRegistration x y h b) v i j =
      v 0 * symdyad (physCol h b x) (physCol h b y) i j /D^2 +
      symdyad (fun l => v (oldLengthSlot l)) (physCol h b y) i j/D-
      symdyad (fun l => v (newLengthSlot l)) (physCol h b x) i j/D := by
  have d : 0<physD b x y := mul_pos (Real.sqrt_pos.mpr A) (sub_pos.mpr W)
  have ds : referenceVaried (lateralLineRegistration x y h b) .old .new=(physD b x y)^2 := by
    rw [native_tilted_pole_square];unfold physD;rw [mul_pow,Real.sq_sqrt A.le,mul_comm]
  rw [eleven_independent_gram_jets _ _ _ d.ne' ds, (native_gram_col W A).1,(native_gram_col W A).2]

def aggregated (r : LinkData ℝ) : StarColumn := ⟨equatorSum r,r .U,r .V⟩

/-- The column used by the tilted signed-angular contraction is exactly the
one produced by the stored native metric and the actual tip-versus-shell
edges; the three individual equatorial components need not coincide. -/
theorem native_actual_column_aggregates (h b p : ℝ) :
    aggregated (physCol h b p)=tipCol h (Bᵣ (lineVel b) northAxis / Real.sqrt (lineA b))
      (Real.sqrt (lineA b)*p) := by
  let F := Bᵣ (lineVel b)
  have e : actualShellVector .E₁+actualShellVector .E₂+actualShellVector .E₃=0 := by
    ext <;> norm_num [actualShellVector,obliqueReferencePoint]
  have g := congrArg F e
  simp only [map_add,map_zero] at g
  have nu : actualShellVector .U=northAxis := rfl
  have nv : actualShellVector .V = -northAxis := by ext <;> norm_num [actualShellVector,obliqueReferencePoint,northAxis]
  unfold aggregated tipCol equatorSum physCol lineShifted
  simp only [nu,nv,map_sub,map_smul,map_neg,smul_eq_mul]
  change StarColumn.mk _ _ _ = StarColumn.mk _ _ _
  congr 1
  · change (Real.sqrt (lineA b)*p-(F _-h*F _)/_)+(Real.sqrt (lineA b)*p-(F _-h*F _)/_)+
      (Real.sqrt (lineA b)*p-(F _-h*F _)/_)=_
    change F _ + F _ + F _ = 0 at g
    rw [show F (actualShellVector .E₃)= -(F (actualShellVector .E₁)+F (actualShellVector .E₂)) by linarith [g]]
    ring
  · ring
  · ring

#print axioms eleven_independent_gram_jets
#print axioms native_gram_col
#print axioms native_pole_slope_from_columns
#print axioms native_actual_column_aggregates
end
end SAQG.Causal.FacetTransport
