import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseClock

/-!
The handed-off bit acts one tick after the common strobe. The first
write conditionally selects the low digit or the parity of the higher
count. On the next tick the same target updates again. The separate
intervention changes only the handed-off cell.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Release
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j k l m r t : Nat} {b d u : Bool}

variable {q f : Bool}

def write (q b d f : Bool) := f ^^ (if d then b else q)
def follow (q b d f : Bool) := !(stored q d f ^^ b)

structure Passed (x : Tape) (n : Nat) (q b d f : Bool) : Prop where
  high : x (n+1)=true
  data : x (n+2)=b
  select : x (n+3)=(!d)
  target : x (n+4)=(stored q d f ^^ !d)

theorem OpenAt.pass (h : OpenAt x n q b d f) : Passed (push x) n q b d f := by
  refine ⟨h.rise,?_,?_,?_⟩
  · rw [push,h.clear,h.strobe,h.release];cases b <;> rfl
  · rw [push,h.select,h.clear,h.strobe];cases d <;> rfl
  rw [push,h.target,h.select,h.clear];cases d <;> rfl

theorem Passed.step (h : Passed x n q b d f) :
    push x (n+4)=write q b d f ∧ push (push x) (n+4)=follow q b d f := by
  have a : push x (n+4)=write q b d f := by
    rw [push,h.target,h.select,h.data]
    cases q <;> cases b <;> cases d <;> cases f <;> rfl
  have y : push x (n+2)=(!b) := by
    rw [push,h.data,h.high]
    cases b <;> rfl
  have z : push x (n+3)=d := by
    rw [push,h.select,h.data,h.high]
    cases b <;> cases d <;> rfl
  refine ⟨a,?_⟩
  rw [push,a,z,y]
  cases q <;> cases b <;> cases d <;> cases f <;> rfl

theorem Passed.edit (h : Passed x n q b d f) (hn : 8≤n) (u : Bool) :
    Passed (alter x (n-8) u) n q u d f := by
  constructor
  · rw [alter,if_neg (by omega),h.high]
  · rw [alter,if_pos (by omega)]
  · rw [alter,if_neg (by omega),h.select]
  rw [alter,if_neg (by omega),h.target]

theorem Passed.acts (h : Passed x n q b d f) (hn : 8≤n) :
    let y := alter x (n-8) (!x (n+2))
    (push y (n+4)≠push x (n+4) ↔ d=true) ∧
    push (push y) (n+4)=(!push (push x) (n+4)) := by
  dsimp only
  rw [h.data,(h.edit hn (!b)).step.1,h.step.1,(h.edit hn (!b)).step.2,h.step.2]
  cases q <;> cases b <;> cases d <;> cases f <;> decide

def stock (d f : Bool) (s : Tape) :=
  Rec.concat panel.testBit 559 (Rec.concat (pins d f).testBit 3 s)

theorem load (hn : 2≤n) (h : Distance x n (4*i+b.toNat))
    (p : Mark (steps x (12*(4*i+b.toNat))) n (prolonged true))
    (l : drop x n=stock d f s) :
    watch x (n+559) i b ∧ OpenAt (steps x (date i)) (n+557) (parity i) b d f := by
  have w : Window x n 559 panel.testBit := by
    intro j l'
    change drop x n j=_
    rw [l,stock,Rec.concat,if_pos l']
  have ok : Works b := by cases b;exact low;exact high
  have y := transmit hn h p w ok
  refine ⟨y,openAt y ?_⟩
  intro j l'
  change drop x (n+559) j=_
  rw [Rec.split,l,stock,Rec.tail,Rec.concat,if_pos l']

end Field.Pair.Prime.SixPulse.Command.Release

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
