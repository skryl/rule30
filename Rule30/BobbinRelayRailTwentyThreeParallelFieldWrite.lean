import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakeGain

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two 34-ray records. After eight forward ticks their only
difference is one raw site. Under each incoming pulse both
records reset exactly and transmit the same full pulse.
-/

namespace Field.Write
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

def code (d : Bool) : Nat := if d then 0x3e2f18ba8 else 0x3e28f8ba8
def load (d : Bool) (s : Tape) := Rec.concat (code d).testBit 34 s
def suffix := parse "00100000"
def slot (d : Bool) (s : Tape) := load d (prefixTape suffix s)

theorem locked (d : Bool) : Steady history history (code d) 34 := by
  cases d <;> apply steady <;> decide +kernel

theorem passive (d : Bool) (s : Tape) :
    Repeat.unscan history (load d s)=load d (Repeat.unscan history s) :=
  by
    have e := locked d
    rw [load,load,Race.Guard.Stable.unpack e.1]
    have eq : ∀i<34,(code d).testBit i=fillTrace history (code d).testBit i :=
      fun i l => (e.2 ⟨i,l⟩).symm
    funext j
    rw [Rec.concat,Rec.concat]
    split
    · have g := Zero.Cycle.undo eq history j (by assumption)
      rw [Repeat.unpacked] at g
      exact g
    rfl

theorem ready (d : Bool) (a : Stable s) : Stable (slot d s) := by
  unfold Stable slot
  rw [passive,show Repeat.unscan history _=_ from prepend suffix a]

theorem endStock (a : drop x n=slot d s) : drop x (n+152)=s := by
  have f : drop x (n+34)=prefixTape suffix s := by
    rw [Rec.split,a,slot,load,Rec.tail]
  rw [show n+152=n+34+width suffix by rw [Nat.add_assoc];rfl]
  exact Field.endStock f

theorem shift (d : Bool) (s : Tape) (k : Nat) :
    fillTrace (stack k) (slot d s)=slot d (fillTrace (stack k) s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stack,Twin.train,fill_append,←show stack k=Twin.train history [] k from rfl,ih]
    have g := Repeat.packed history (slot d (fillTrace history (fillTrace (stack k) s)))
    rw [slot,passive,passiveAll,Repeat.unpacked] at g
    exact g

theorem across (h : Distance x n i) (a : drop (steps x (12*i)) n=slot d s) :
    Distance x (n+152) i := by
  change drop (steps x (12*i)) n=Rec.concat (code d).testBit 34 (prefixTape suffix s) at a
  obtain ⟨w,e⟩ := Stage.unpack a
  have g := (locked d).periods w i (by rw [At,train_size];exact h)
  rw [At,train_size] at g
  rw [show n+152=n+34+width suffix by rw [Nat.add_assoc];rfl]
  exact Field.across g e

end Field.Write

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
