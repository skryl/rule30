import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeTest

/-!
Supply the arbitrary unscaled zero test at any age. The raw
continuation appears unchanged on the initial row. At the end of
execution it has seen only complete periods, of a known number.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Shield (Frame)

def hold (j : Nat) (s : Tape) := fillTrace (stack j) s
def depth (j : Nat) := 10*(95+j)
def cover (j : Nat) := 1682+168*(95+j)
def origin (j : Nat) := depth j+60
def width (j : Nat) := cover j+994
def prep (j : Nat) (s : Tape) := reserve j (sensor (Shield.barrier (95+j) (hold (depth j) s)))
def stock (j : Nat) (s : Tape) := prep j (tape Flag.adapter s)

theorem total (j k : Nat) (s : Tape) : hold k (hold j s)=hold (j+k) s := by
  rw [hold,hold,hold,stack,stack,stack,Nat.add_comm j k,append_train,fill_append]

theorem aligned : Frame sensor 1682 (12*95) :=
  Flag.timed.thenDo (((Frame.plain (Flag.tiles plate)).delay 22).thenDo
    ((((Frame.plain (Trio.Logic.fixed Weight.Six.raw.testBit 114)).inverse
      Weight.Six.prelude.reverse).thenDo
      ((Frame.plain (Flag.tiles Weight.Six.suffix)).delay 9)).thenDo
      (Flag.timed.thenDo ((Frame.plain (Flag.tiles Weight.Six.back)).delay 5))))

theorem shield (j : Nat) : Prefix (prep j) (cover j) := by
  obtain ⟨p,q,h⟩ := aligned.install j
  have e : prep j=p := by
    funext s
    rw [prep,h,reserve,hold,depth,Repeat.unpacked]
  rw [e]
  exact q

theorem size (j : Nat) : Prefix (stock j) (width j) :=
  (shield j).thenDo (Flag.tiles Flag.adapter)

theorem cancel (j : Nat) (s : Tape) :
    hold j (prep j s)=sensor (Shield.barrier (95+j) (hold (depth j) s)) := by
  rw [hold,prep,reserve,Repeat.packed]

theorem start (hn : 2≤n) (h : Weight.State x n i a) (f : drop x n=hold j (prep j s)) :
    let b := decide (i=0)
    Running (steps x 1140) (n+1682) (Flag.residue b) b ∧
      drop (steps x 1140) (n+1682)=Shield.barrier (95+j) (hold (depth j) s) :=
  test hn h (f.trans (cancel j s))

theorem repair (hn : 2≤n) (h : Weight.State x n i a) (f : drop x n=hold j (prep j s)) :
    let b := decide (i=0)
    Running (steps x (1140+108*(95+j))) (n+cover j) (Flag.residue b) b ∧
      drop (steps x (1140+108*(95+j))) (n+cover j)=hold (depth j) s := by
  obtain ⟨g,p⟩ := start hn h f
  rw [cover,steps_add,←Nat.add_assoc]
  exact Shield.repair (95+j) (by omega) g p

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
