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

/-- The return time is fixed even if the emerging count is not the input. -/
def outgoing (i j : Nat) (r : Route) : Bool :=
  valid (register (decide (i=0))) r.between v.back r.hops &&
    decide (i+charge r.hops=v.after+j)

theorem transfer {p : List Hop} {r : Route} {j : Nat}
    (e : v.entrance p=true) (a : v.passage i r=true) (b : v.outgoing i j r=true)
    (hn : 2≤n) (h : Running x n i false) (d : drop x n=v.load s) :
    Running (steps x v.duration) (n+v.size) j (decide (i=0)) ∧
    drop (steps x v.duration) (n+v.size)=s := by
  rw [entrance,Bool.and_eq_true,decide_eq_true_eq] at e
  rw [outgoing,Bool.and_eq_true,decide_eq_true_eq] at b
  have first := verify e.1
  have last := verify b.1
  rw [e.2] at first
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
  have leave {x s : Tape} {n : Nat}
      (hn : 2≤n) (q : Distance x n i) (m : Mark (steps x (12*i)) n r.between)
      (l : drop x n=tape v.back (reserve v.after s)) :
      Running (steps x (12*v.after)) (n+span v.back) j (decide (i=0)) ∧
      drop (steps x (12*v.after)) (n+span v.back)=s := by
    have loadAt : drop (steps x (12*i)) n=tape v.back (fillTrace (stack i) (reserve v.after s)) := by
      rw [Repeat.before,show trace _ _ _=stack i from q,l]
      exact last.shift _ _
    obtain ⟨g,w⟩ := last.issue hn m loadAt
    have y : Distance x (n+span v.back) (v.after+j) := by
      rw [Distance,←b.2,Nat.mul_add,steps_add,Nat.add_comm (12*i),
        Profile.join,reverse_cancel,show trace _ _ _=_ from g,
        show trace _ _ _=_ from last.through q loadAt,Nat.add_comm i,←append_train]
    refine ⟨⟨y.split.2,?_⟩,?_⟩
    · rw [←steps_add,←Nat.mul_add,←b.2,Nat.mul_add,steps_add]
      exact w
    rw [Repeat.before,show trace _ _ _=stack v.after from y.split.1,last.after l,
      reserve,Repeat.packed]
  have result := leave (by omega) clk ⟨tag⟩ t
  rw [duration,size,steps_add,steps_add,←Nat.add_assoc,←Nat.add_assoc]
  exact result

/-- Check any finite table of final counts. Every entry has the same raw
    load and the marker always reports whether the input was zero. -/
theorem drive (limit : Nat) (effect : Nat → Nat) (p : List Hop) (r : Fin (limit+1) → Route)
    (e : v.entrance p=true)
    (a : ∀i,v.passage i.val (r i)=true)
    (b : ∀i,v.outgoing i.val (effect i.val) (r i)=true)
    (hn : 2≤n) (hi : i≤limit) (h : Running x n i false) (d : drop x n=v.load s) :
    Running (steps x v.duration) (n+v.size) (effect i) (decide (i=0)) ∧
    drop (steps x v.duration) (n+v.size)=s :=
  v.transfer e (a ⟨i,by omega⟩) (b ⟨i,by omega⟩) hn h d

theorem works {p : List Hop} {r : Route}
    (e : v.entrance p=true) (a : v.passage i r=true) (b : v.exitOK i r=true)
    (hn : 2≤n) (h : Running x n i false) (d : drop x n=v.load s) :
    Running (steps x v.duration) (n+v.size) i (decide (i=0)) ∧
    drop (steps x v.duration) (n+v.size)=s := by
  apply v.transfer e a _ hn h d
  rw [exitOK,Bool.and_eq_true,decide_eq_true_eq] at b
  rw [outgoing,Bool.and_eq_true,decide_eq_true_eq,b.2]
  exact ⟨b.1,Nat.add_comm ..⟩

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
