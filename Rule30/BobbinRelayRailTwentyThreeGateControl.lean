import Rule30.BobbinRelayRailTwentyThreeGate

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Gate
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
open Switch
open Transit.Panel (Matches)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 512

/-!
The command cell t−4 is independent of the operand. Each tick it
chooses whether the physical XOR gate at t+1−6 sees the live payload
on t−5, or a constant high. This proves the sensitivity relation
by direct use of the Rule 30 update, without a read inside the run.
-/

def signal (k r t : Nat) := frame (raw k r false) t (-4)
def responds (k r t : Nat) := value k r false t ^^ value k r true t

theorem same_signal (k r t : Nat) (b : Bool) :
    frame (raw k r b) t (-4)=signal k r t := by
  have h : Matches (raw k r b) (raw k r false) (-5) := by
    intro i l; rw [raw,raw,if_neg (by omega),if_neg (by omega)]
  exact h.time t _ (by decide)

theorem write (k r t : Nat) (b : Bool) :
    value k r b (t+1)=(value k r b t ^^
      ((frame (raw k r false) t (-5) ^^ b) || signal k r t)) := by
  rw [value,one,show (-6:Int)+1= -5 by rfl,show (-6:Int)+2= -4 by rfl,same_signal,operand]
  rfl

theorem command (k r t : Nat) :
    responds k r (t+1)=(responds k r t ^^ !signal k r t) := by
  rw [responds,responds,write,write]
  exact (by decide : ∀ a b c d : Bool,
    ((a ^^ ((c ^^ false) || d)) ^^ (b ^^ ((c ^^ true) || d)))=((a ^^ b) ^^ !d)) _ _ _ _

theorem same_before {k r t : Nat} (l : t≤23*k) :
    signal k r t=frame (board 0 (constant false)) t (-4) := by
  have h : Matches (raw k r false) (gap k (constant false) r) (-5) := by
    intro i u;rw [raw,if_neg (by omega)]
  exact (h.time t _ (by decide)).trans (Switch.safe k _ r t l _ (by decide))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Gate
