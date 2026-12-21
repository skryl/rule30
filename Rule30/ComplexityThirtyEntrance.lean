import Rule30.ComplexityThirtyGrow
import Rule30.ComplexityThirtyStart
import Rule30.ComplexityThirtyPulse
import Rule30.ComplexityThirtyTiles
import Rule30.ComplexityHorizonDivide
import Rule30.BobbinLogicTailPrimeWeightProgram

/-! A passive entrance can wait for any pulse count. The 18,230-ray
section extends the marker while keeping every pulse. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 2400
set_option exponentiation.threshold 65536

namespace Thirty
open Horizon
variable {x s : Tape} {n i : Nat}

theorem through (u : List Tile) (h : Distance x n i)
    (d : drop (steps x (12*i)) n=tape u s) : Distance x (n+span u) i := by
  induction u generalizing n with
  | nil => exact h
  | cons a u ih =>
    rw [tape,place] at d
    have g := (steadyTile a).periods (Stage.unpack d).1 i (by rw [At,train_size];exact h)
    rw [At,train_size] at g
    rw [span,←Nat.add_assoc]
    exact ih g (Stage.unpack d).2

theorem added (h : Mark x n short) (d : drop x n=tape stretch s) :
    Distance x (n+18230) 940 ∧
    Seen (steps x (12*940)) (n+18230) 2100 marker := by
  have window : Window x n 18230 stretched.testBit := by
    rw [←shape.1,←shape.2]
    intro j hj
    exact (congrFun d j).trans (pack stretch s j hj)
  have signal := (exact_word _).mpr h.future
  have r : Seen x (n+18230) (12*940+2100) (pulse 940 + 4^(12*940)*marker) :=
    Horizon.checked (m:=40) (t:=13340) (u:=encode short) (b:=withTail 940 marker)
      (by decide) window signal grow
  obtain ⟨a,b⟩ := Horizon.separate r (fits 940)
  exact ⟨(seen _ _ _).mp a,b⟩

def preload (s : Tape) := tape stretch (reserve 940 s)

theorem stretch_run (h : Distance x n i) (q : Mark (steps x (12*i)) n short)
    (d : drop x n=preload s) :
    Seen (steps x (12*940)) (n+18230) (12*i+2100) (withTail i marker) ∧
    drop (steps x (12*940)) (n+18230)=s := by
  have e : drop (steps x (12*i)) n=tape stretch (fillTrace (stack i) (reserve 940 s)) := by
    rw [Repeat.before,show trace _ _ _=_ from h,d,preload]
    exact Weight.waiting _ _ _
  obtain ⟨a,b⟩ := added q e
  have y : Distance x (n+18230) (940+i) := by
    have z := through stretch h e
    rw [shape.1] at z
    rw [Distance,Nat.add_comm 940 i,Nat.mul_add,steps_add,Nat.add_comm (12*i),
      Profile.join,reverse_cancel,show trace _ _ _=_ from a,
      show trace _ _ _=_ from z,Nat.add_comm i,append_train]
  rw [←steps_add,Nat.add_comm,steps_add] at b
  refine ⟨((seen _ _ _).mpr y.split.2).append b (fits i),?_⟩
  have tail : drop x (n+18230)=reserve 940 s := by
    rw [←shape.1,Rec.split,d,preload,Prime.tail]
  rw [Repeat.before,show trace _ _ _=stack 940 from y.split.1,tail,reserve,Repeat.packed]

def entrance (s : Tape) := tape stem (reserve 33 (preload s))

theorem receive (hn : 2≤n) (h : Running x n i false) (d : drop x n=entrance s) :
    Seen (steps x 11676) (n+18824) (12*i+2100) (withTail i marker) ∧
    drop (steps x 11676) (n+18824)=s := by
  obtain ⟨p,q,t⟩ := Weight.Six.carry first hn h.pulses h.mark d
  have u := stretch_run p q t
  rw [←steps_add,Nat.add_assoc] at u
  exact u

end Thirty
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
