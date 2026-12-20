import Rule30.BobbinLogicTailPrimeWeightTrigger

/-!
A finite count test can be certified in three parts. Two passive
adapters handle the incoming and outgoing marker words. Only the
middle field needs to be checked separately on each count.

All three parts share one preloaded tape and one time budget. In
particular the per-count certificates are proofs about that tape.
The machine never consults them.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime.Weight.Range
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 3000000

structure Device where
  front : List Tile
  input : Trace
  before : Nat
  width : Nat
  raw : Nat
  prelude : Trace
  back : List Tile
  after : Nat

structure Route where
  between : Trace
  cuts : List Cut
  hops : List Hop

namespace Device
variable (v : Device) {i n : Nat} {x s : Tape}

def active (s : Tape) := Rec.concat v.raw.testBit v.width
  (Repeat.unscan v.prelude.reverse (tape v.back (reserve v.after s)))

def load (s : Tape) := tape v.front (reserve v.before (v.active s))

def duration := 12*v.before+v.prelude.length+12*v.after
def size := span v.front+v.width+span v.back

def entrance (p : List Hop) : Bool :=
  valid v.input (register false) v.front p && decide (charge p=v.before)

def passage (i : Nat) (r : Route) : Bool :=
  parts ((stack i).reverse++v.input)
    (v.prelude++((stack i).reverse++r.between)) r.cuts v.width v.raw

def exitOK (i : Nat) (r : Route) : Bool :=
  valid (register (decide (i=0))) r.between v.back r.hops &&
    decide (charge r.hops=v.after)

theorem works {p : List Hop} {r : Route}
    (e : v.entrance p=true) (a : v.passage i r=true) (b : v.exitOK i r=true)
    (hn : 2≤n) (h : Running x n i false) (d : drop x n=v.load s) :
    Running (steps x v.duration) (n+v.size) i (decide (i=0)) ∧
    drop (steps x v.duration) (n+v.size)=s := by
  rw [entrance,Bool.and_eq_true,decide_eq_true_eq] at e
  rw [exitOK,Bool.and_eq_true,decide_eq_true_eq] at b
  have first := verify e.1
  have last := verify b.1
  rw [e.2] at first
  rw [b.2] at last
  obtain ⟨clock,port,u⟩ := Six.carry first hn h.pulses h.mark d
  have y : Mark (steps x (12*v.before)) (n+span v.front)
      ((stack i).reverse++v.input) := by
    refine ⟨clock.future.join ?_⟩
    rw [List.length_reverse,stack,train_size]
    exact port.future
  rw [active] at u
  obtain ⟨win,tail⟩ := Stage.unpack u
  have reach := (parts_ok (by omega) y win a).future
  rw [←List.reverse_reverse v.prelude] at reach
  obtain ⟨start,arrive⟩ := Live.split reach
  rw [List.length_reverse] at arrive
  rw [At,List.length_reverse] at start
  have t : drop (steps (steps x (12*v.before)) v.prelude.length)
      (n+span v.front+v.width)=tape v.back (reserve v.after s) := by
    rw [Repeat.before,show trace _ _ _=v.prelude.reverse from start,tail,Repeat.packed]
  obtain ⟨clk,tag⟩ := Live.split arrive
  rw [At,stack,train_size] at clk
  rw [stack,train_size] at tag
  obtain ⟨c,g,z⟩ := Six.carry last (by omega) clk ⟨tag⟩ t
  rw [duration,size,steps_add,steps_add,←Nat.add_assoc,←Nat.add_assoc]
  exact ⟨⟨c,g⟩,z⟩

def trigger (k : Nat) (p : List Hop) (r : Fin (2*k) → Route)
    (e : v.entrance p=true)
    (a : ∀i,v.passage i.val (r i)=true)
    (b : ∀i,v.exitOK i.val (r i)=true) : Rule30.Complexity.Sweep.Trigger k where
  ticks := v.duration
  width := v.size
  pack := v.load
  works := by
    intro x s j i hn hi
    exact v.works e (a ⟨i,hi⟩) (b ⟨i,hi⟩) hn

end Device
end Field.Pair.Prime.Weight.Range
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
