import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowResidue

/-! One input patch, one repeating program, no stage limit. Count full periods before the trigger for the quotient. Count fixed-offset samples until the first high for the complementary remainder. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {d i r z : Nat}

def report (y : Row) (d r z : Nat) := first y d r ∧
  (∀k<z,lagBit y d r k=false) ∧ lagBit y d r z=true

theorem produced (h : 0<d) (i : Nat) :
    report (machine d i) d (hit d i) (complement d i) := by
  refine ⟨firstAt (load i) h,?_,?_⟩
  · intro k a
    exact (lagRead (load i) h (Nat.le_of_lt a)).trans (beq_eq_false_iff_ne.mpr (Nat.ne_of_lt a))
  exact (lagRead (load i) h (Nat.le_refl _)).trans (beq_self_eq_true _)

theorem agrees {y : Row} {s k : Nat} (a : report y d r z) (v : report y d s k) :
    r=s ∧ z=k := by
  obtain ⟨u,t,w⟩ := a
  obtain ⟨b,c,e⟩ := v
  have g := unique u b
  subst s
  refine ⟨rfl,?_⟩
  rcases Nat.lt_trichotomy z k with l|l|l
  · rw [c z l] at w;contradiction
  · exact l
  rw [t k l] at e;contradiction

theorem quotient (h : 0<d) (i : Nat) : hit d i/(d+1)=i/d := by
  let e := if i%d=0 then 0 else 1
  have v : i%d+e<d+1 := by
    have k := Nat.mod_lt i h
    unfold e;split <;> omega
  have a : hit d i=i%d+e+(d+1)*(i/d) := by
    have k := Nat.mod_add_div i d
    rw [Nat.succ_mul,hit,ceiling]
    unfold e
    omega
  rw [a,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt v,Nat.zero_add]

def residual (d z : Nat) := if z=0 then 0 else d-z

theorem division (h : 0<d) (i : Nat) :
    (∃r z,report (machine d i) d r z) ∧
    ∀r z,report (machine d i) d r z →
      z<d ∧ r/(d+1)=i/d ∧ residual d z=i%d := by
  have v := produced h i
  refine ⟨⟨_,_,v⟩,?_⟩
  intro r z a
  obtain ⟨rfl,rfl⟩ := agrees v a
  refine ⟨(phaseAt h i).2,quotient h i,?_⟩
  have b := Nat.mod_lt i h
  unfold residual complement
  split <;> split <;> omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
