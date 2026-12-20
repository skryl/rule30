import Rule30.GridRevisitVisitQuadPulseSecond

/-!
The 46 clocks before the next result have identical influence on the upper strip in the waiting and marker cases. The only possible difference is a flip on ray 39 at the last clock.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Recall
open Arithmetic (Agree iterate)
open Twin.Stage
open Field.Link

def entry (h : Bool) (r : Nat) := if r=0 then edge h else Probe.live
def key (h : Bool) (r : Nat) := h || decide (0<r)
def change (h : Bool) (r : Nat) (b : Bool) := if key h r then false else b
def record (h b : Bool) := Switch.drive h b

variable {x y s : Tape} {n m i k d : Nat} {h b c : Bool}

private theorem checked (b h : Bool) (d : Nat) :
    examine 37 (Switch.header b false) [] (entry h d) (record (key h d) b).reverse=true := by
  cases d with
  | zero => cases b <;> cases h <;> decide +kernel
  | succ d =>
    rw [entry,if_neg (by omega),key,decide_eq_true (by omega : 0<d+1),Bool.or_true]
    cases b <;> decide +kernel

theorem front (hn : 2≤n) (f : Future x n (entry h d))
    (e : Agree 39 (drop x n) (Switch.board b c s)) :
    trace (steps x 46) (n+39) 46=record (key h d) b := by
  have z : ∀ p q : Bool, ∀r : Fin 39,(Switch.header p q).testBit r.val=
      (Switch.header p false).testBit r.val := by decide +kernel
  have w : Window x n (37+2) (Switch.header b false).testBit :=
    fun j l => (e j l).trans ((if_pos (by omega : j<116)).trans (z b c ⟨j,l⟩))
  have v := checked b h d
  rw [past_irrelevant (by unfold entry;split <;> cases h <;> decide : 4≤(entry h d).length) _ _ _ (trace x n 4)] at v
  have u := examine_ok hn w rfl f v
  have a : (record (key h d) b).length=46 := by cases key h d <;> cases b <;> rfl
  rw [Future,List.reverse_reverse,List.length_reverse,a] at u
  exact u

theorem flip (b : Bool) (x : Tape) (i : Nat) :
    fillTrace (record false b) x i=
      if i=0 then (fillTrace (record true b) x 0 ^^ b) else fillTrace (record true b) x i := by
  cases b
  · by_cases e : i=0
    · subst i;rw [if_pos rfl,Bool.xor_false];rfl
    rw [if_neg e];rfl
  · let y := fillTrace (record true true).tail x
    change fill warm y i=(if i=0 then fill cold y 0 ^^ true else fill cold y i)
    match i with
    | 0 => rw [if_pos rfl,fill,fill,show cold.opened=false by rfl,Bool.xor_false];rfl
    | 1 => rfl
    | i+2 => rfl

private theorem train (x : Tape) (m : Nat) :
    fillTrace (stack m) x=iterate (fillTrace history) m x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [show stack (m+1)=history++stack m from rfl,fill_append,ih];rfl

def span (k i : Nat) := 12*lane k i


theorem first (a : Running x n (2+d) h) :
    trace (steps x 8) n 8=Dispatch.idle 8 ∧ Future (steps x 8) n (entry h d) := by
  cases d with
  | zero => exact border a
  | succ d =>
    rw [show 2+(d+1)=3+d by omega] at a
    have f : Future x n ((Dispatch.idle 8).reverse++Probe.live) := a.pulses.split.1.future
    exact Live.split f

theorem turn (a : Running x n (lane k i+(2+d)) h) :
    Agree k (drop (steps x (span k i+8)) n) (drop (steps x 8) n) := by
  have u : trace (steps x (span k i)) n (span k i)=stack (lane k i) := a.pulses.split.1
  have r := (first a.delay).1
  rw [show lane k i+(2+d)=2+(lane k i+d) by omega] at a
  have v := (first a).1
  unfold span at *
  rw [steps_add,Repeat.before,r,Repeat.before x,u,Repeat.before x,v,train]
  exact fillLocalMany ((law history).repeats k i (drop x n)) _

theorem read (hn : 2≤n) (a : Running x n (lane k i+(2+d)) h)
    (l : 0<lane k i)
    (e : Agree 39 (drop (steps x 8) n) (Switch.board b c s))
    (j : Nat) (r : j+39<k) :
    steps x (span k i+54) (n+39+j) =
      if j=0 then (steps x 54 (n+39) ^^ change h d b) else steps x 54 (n+39+j) := by
  have m := turn a
  have g : Agree 39 (drop (steps x (span k i+8)) n) (Switch.board b c s) :=
    fun t lt => (m _ (by omega)).trans (e _ lt)
  have q := front hn (first a.delay).2 g
  rw [show lane k i+(2+d)=2+(lane k i+d) by omega] at a
  have z := front hn (first a).2 e
  rw [←steps_add x,←show span k i=12*lane k i by rfl] at q
  rw [key,decide_eq_true (by omega : 0<lane k i+d),Bool.or_true] at z
  have v : drop (steps x (span k i+54)) (n+39)=
      fillTrace (record (key h d) b) (drop (drop (steps x (span k i+8)) n) 39) := by
    rw [show span k i+54=span k i+8+46 by omega,steps_add,Repeat.before,q,Rec.split]
  have u : drop (steps x 54) (n+39)=
      fillTrace (record true b) (drop (drop (steps x 8) n) 39) := by
    rw [show 54=8+46 by decide,steps_add,Repeat.before,z,Rec.split]
  have p : Agree (k-39) (drop (drop (steps x (span k i+8)) n) 39)
      (drop (drop (steps x 8) n) 39) := fun t lt => m (39+t) (by omega)
  change drop (steps x (span k i+54)) (n+39) j=
      if j=0 then (drop (steps x 54) (n+39) 0 ^^ change h d b) else drop (steps x 54) (n+39) j
  rw [v,u,fillLocalMany p _ j (by omega),Recall.change]
  cases key h d with
  | false => exact flip b _ j
  | true => by_cases e : j=0 <;> simp [e]

end Quad.Pulse.Recall

end Rule30.Grid.Revisit.Visit
