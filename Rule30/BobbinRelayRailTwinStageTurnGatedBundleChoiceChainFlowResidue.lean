import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowShared

/-! From a front zero a second sampler can move by a fixed displacement. Its first high is the complementary residue. A multiple of d produces a high immediately. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {d r z i n B : Nat} {f : Tape → Tape}

def lagBit (y : Row) (d r z : Nat) :=
  Rule30.run y (date d r+780+(14850+1140*d)*z)
    (place d r-340-↑((6946+547*d)*z : Nat))

theorem shift (y : Row) (d r z : Nat) :
    lagBit y d r z=probe y (constant d) (r+z) r := by
  have w := motion d (r+z)
  dsimp only [lagBit,probe,date,place]
  rw [w.1,w.2,rate,size,span]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one]
  congr 1 <;> omega

theorem noGain (u : Program) (j r z : Nat) (v : z≤state u j r) :
    earned u j (r+z)=earned u j r := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [←Nat.add_assoc,earned,ih (by omega),untilZero u j r z (by omega),credit,
      show (state u j r-z==0)=false by simp;omega]
    rfl

def complement (d i : Nat) := if i%d=0 then 0 else d-i%d

theorem phaseAt (h : 0<d) (i : Nat) :
    state (constant d) 0 (hit d i)=complement d i ∧ complement d i<d := by
  have e := (atHit h i).2
  have m := Nat.mod_add_div i d
  have v := Nat.mod_lt i h
  unfold complement
  unfold ceiling at e
  split
  · rw [if_pos (by assumption),Nat.add_zero] at e;omega
  rw [if_neg (by assumption),Nat.mul_succ] at e;omega

theorem lagRead (p : Supports f n B i 0) (h : 0<d) (v : z≤complement d i) :
    lagBit (row f n B 0 (constant d)) d (hit d i) z=(z==complement d i) := by
  have l : z≤state (constant d) 0 (hit d i) := by rw [(phaseAt h i).1];exact v
  have t := (screen p (constant d) (hit d i+z)).2.1
  rw [noGain _ _ _ _ l,untilZero _ _ _ _ l,(atHit h i).1,←hit,(phaseAt h i).1] at t
  rw [shift,t _ (by unfold credit;omega)]
  by_cases b : z=complement d i
  · rw [b];simp [credit]
  unfold credit
  rw [show (complement d i-z==0)=false by simp;omega,beq_eq_false_iff_ne.mpr b]
  simp

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
