import Rule30.BobbinRelayRailTwentyThreeParallelRippleRun
import Rule30.BobbinRelayRailTwinStageRaceGuardStable

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A literal repeating twenty-cell exterior. Each period serves as
the next (1,0) adder, so an arbitrary generated carry drives every
later stage. Its sum output is the opposite bit.
-/

namespace Ripple
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter


def wave (w : Nat) := Stage.periodic 20 w.testBit
def tail := wave (code true false)

theorem copies (w : Nat) : wave w=Rec.concat w.testBit 20 (wave w) :=
  (Stage.fixed (l:=20) w.testBit 1).symm

theorem stable : Repeat.unscan history tail=tail := by
  have e : Steady history history (code true false) 20 := by
    apply steady <;> decide +kernel
  have u (s : Tape) : Repeat.unscan history (Rec.concat (code true false).testBit 20 s)=
      Rec.concat (code true false).testBit 20 (Repeat.unscan history s) := by
    rw [Race.Guard.Stable.unpack e.1]
    have equal : ∀i<20,(code true false).testBit i=
        fillTrace history (code true false).testBit i :=
      fun i hi => (e.2 ⟨i,hi⟩).symm
    funext i
    rw [Rec.concat,Rec.concat]
    split
    · have g := Zero.Cycle.undo equal history i (by assumption)
      rw [Repeat.unpacked] at g
      exact g
    rfl
  unfold tail
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [copies,u,Rec.concat,Rec.concat]
    split
    · rfl
    exact ih _ (by omega)

theorem literal : tail=load true false tail := by
  rw [load,stable]
  exact copies _

variable {x : Tape} {n : Nat}

theorem forever (hn : 2≤n) (d : drop x (n+1)=tail) (k : Nat) :
    endBit x n k=x n ∧ drop (steps x (12*k)) (n+20*k+1)=tail ∧
    steps x (12*k+4) (n+20*k+6)=(!x n) := by
  induction k with
  | zero =>
    have g := (add hn (d.trans literal)).1
    rw [show sum (x n) true false=(!x n) by cases x n <;> rfl] at g
    exact ⟨rfl,d,g⟩
  | succ k ih =>
    obtain ⟨_,p,t⟩ := add (by omega) (ih.2.1.trans literal)
    have e (b : Bool) : Parallel.carry b true false=b := by cases b <;> rfl
    rw [e,show steps x (12*k) (n+20*k)=x n from ih.1,←steps_add] at p
    rw [←steps_add,show n+20*k+21=n+20*k+20+1 by omega] at t
    have g := (add (by omega) (t.trans literal)).1
    rw [p,←steps_add,show sum (x n) true false=(!x n) by cases x n <;> rfl] at g
    rw [endBit,Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc]
    exact ⟨p,t,g⟩

end Ripple

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
