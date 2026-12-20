import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairMeterEmit
import Rule30.GridRevisitVisitQuadPulseBeatRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A waiting 96-tick countdown clock controls a Toffoli operation. The three other bits begin on consecutive raw rays, survive every waiting visit, and recur until the final one.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Port
open Rule30.Grid.Revisit.Visit.Quad.Pulse

def pins (b d c : Bool) := 2*b.toNat+4*d.toNat+8*c.toNat
def code (b d c : Bool) := 0x2da8+(pins b d c) * 2^20
def board (b d c : Bool) (s : Tape) := Rec.concat (code b d c).testBit 24 s

structure State (x : Tape) (n i : Nat) (b d c : Bool) : Prop where
  run : Running x n (8*i) false
  window : Window x n 24 (code b d c).testBit

variable {x s : Tape} {n i j : Nat} {b d c : Bool}

theorem State.boot (h : State x n i b d c) : Beat.Boot .long x n i := by
  have a : ∀b d c : Bool, ∀j : Fin 20,
      (code b d c).testBit j.val=(Beat.word .long).testBit j.val := by decide +kernel
  exact ⟨h.run,fun k hk => (h.window k (by change k<20 at hk;omega)).trans (a b d c ⟨k,hk⟩)⟩

theorem cycle (b d c : Bool) :
    Repeat.manyBits (stack 8) (code b d c)%2^24=code b d c := by
  cases b <;> cases d <;> cases c <;> decide +kernel

theorem State.next (h : State x n (i+1) b d c) :
    State (steps x 96) n i b d c := by
  have f := h.run
  rw [Nat.mul_succ,Nat.add_comm] at f
  have t : trace (steps x 96) n 96=stack 8 := f.pulses.split.1
  refine ⟨f.delay,?_⟩
  intro j l
  change drop (steps x 96) n j=_
  have z := fillLocalMany (x:=drop x n) (y:=(code b d c).testBit) h.window (stack 8) j l
  rw [Repeat.before,t,z,Repeat.many_ok]
  have g := congrArg (fun m : Nat => m.testBit j) (cycle b d c)
  dsimp only at g
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] at g
  exact g

theorem State.visit (h : State x n i b d c) (l : j≤i) :
    State (steps x (96*j)) n (i-j) b d c := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have g := ih (by omega)
    rw [show i-j=(i-(j+1))+1 by omega] at g
    rw [Nat.mul_succ,steps_add]
    exact g.next

def placed (b d c : Bool) :=
  Repeat.manyBits (Beat.lead .long) (pins b d c)%16

theorem State.start (hn : 2≤n) (h : State x n i b d c) :
    let y := steps x 13
    Mark y (n+20) (register (decide (0<i))) ∧ Window y (n+20) 4 (placed b d c).testBit := by
  obtain ⟨f,g⟩ := Beat.start hn h.run h.boot.2
  rw [show Beat.emit .long (8*i==0)=decide (0<i) by cases i <;> simp [Beat.emit] <;> omega] at g
  refine ⟨g.mark,?_⟩
  have m : Window x (n+20) 4 (pins b d c).testBit := by
    have a : ∀b d c : Bool, ∀j : Fin 4,
        (code b d c).testBit (20+j.val)=(pins b d c).testBit j.val := by decide +kernel
    intro r l
    rw [Nat.add_assoc,h.window _ (by omega)]
    exact a b d c ⟨r,l⟩
  intro r l
  change drop (steps x (Beat.wait .long)) (n+Beat.width .long) r=_
  have z := fillLocalMany (x:=drop x (n+20)) (y:=(pins b d c).testBit) m
    (Beat.lead .long) r l
  change drop (steps x (Beat.wait .long)) (n+Beat.width .long) r=
    (Repeat.manyBits (Beat.lead .long) (pins b d c)%2^4).testBit r
  rw [Repeat.before,f,show Beat.width .long=20 from rfl,z,Repeat.many_ok,
    Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

end Port

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
