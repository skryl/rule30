import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandRetain

/-!
Two isolated signals travel across an arbitrarily long blank gap before entering WestEight.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Two bits move right through the gap. -/
def frontWord (u z : Bool) := (u ^^ z).toNat + 2*(!u).toNat

/-- Six leading bits of a left-moving pulse. The first turn
changes 1 to 19, after which these six recur unchanged. -/
def pulseWord (v r : Bool) := if v then 0 else if r then 19 else 1

def lane (n : Nat) (u v z r : Bool) (i : Nat) :=
  if i<16*n then (frontWord u z).testBit i
  else (pulseWord v r).testBit (i-16*n)

def Gap (x : Row) (a : Int) (n : Nat) (u v z r : Bool) :=
  ∀i : Nat,i<16*n+6 → x (a+↑i)=lane n u v z r i

def carrier (u z : Bool) (t : Nat) := if t%2=0 then (u ^^ z) else !z

def pairWord (u z : Bool) (t : Nat) := (carrier u z t).toNat + 2*(!u).toNat

theorem frontSize (u z : Bool) : frontWord u z<4 := by
  cases u <;> cases z <;> decide

theorem clear (u z : Bool) {i : Nat} (a : 2≤i) : (frontWord u z).testBit i=false := by
  have h : 2^2≤2^i := Nat.pow_le_pow_right (by decide) a
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (frontSize u z) h)

theorem pairStep (u z : Bool) (t : Nat) :
    update 1 (pairWord u z t)=pairWord u z (t+1) := by
  unfold pairWord carrier
  by_cases e : t%2=0
  · rw [if_pos e,if_neg (by omega)]
    cases u <;> cases z <;> decide +kernel
  rw [if_neg e,if_pos (by omega)]
  cases u <;> cases z <;> decide +kernel

theorem pairTime (u z : Bool) (t : Nat) :
    evolve (frontWord u z) t=pairWord u z t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve,ih,pairStep]

theorem pairBits (u z : Bool) (t : Nat) :
    (pairWord u z t).testBit 0=carrier u z t ∧ (pairWord u z t).testBit 1= !u := by
  unfold pairWord
  cases carrier u z t <;> cases u <;> decide

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
