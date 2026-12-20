import Rule30.GridRevisitPhaseDelayRateLookup
import Rule30.HiddenFollowWanderStation

/-!
A live bit changes the duration of the next bare read. A second bare
read balances the total time, and the remaining two instructions
invert the bit once per round. This makes a delay measured in 3094
ticks select a raw parity bit on an input-independent periodic tape.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Rate.Rank
open HiddenFollow HiddenFollow.Phase
open Phase.Wander (Cmd code space shift Live remain)
open Tally (Section Placed)
open HiddenTile.Relay (put)
open Ruler (frame)

def warmup : List Cmd := [.bare,.bare]
def cycle : List Cmd := [.bare,.bare,.op .invert,.op .hold]
def line : Nat → List Cmd
  | 0 => []
  | n+1 => cycle++line n
def work (n : Nat) := warmup++line n
def toggle (d : Bool) (n : Nat) := d ^^ decide (n%2=1)
def date (k : Nat) := 3020+12354*k
def hop (d : Bool) := if d then 871 else 905
def gap (d : Bool) : Int := if d then 323 else 289
def Ready (x : Row) (i : Int) (d : Bool) := ∀n,Live x (i-519) d (line n)

theorem append (n k : Nat) : line (n+k)=line n++line k := by
  induction n with
  | zero => simp [line]
  | succ n ih => rw [Nat.succ_add,line,line,ih,List.append_assoc]

theorem effects (d : Bool) (n : Nat) :
    space (line n)=12354*n ∧ Wander.time d (line n)=9260*n ∧ Wander.value d (line n)=toggle d n := by
  induction n generalizing d with
  | zero => cases d <;> decide
  | succ n ih =>
    obtain ⟨a,_,v,t,_⟩ := Wander.algebra d cycle (line n)
    have e : space cycle=12354 ∧ Wander.time d cycle=9260 ∧ Wander.value d cycle=(!d) :=
      by cases d <;> decide
    rw [line,a,t,v,e.1,e.2.1,e.2.2,(ih (!d)).1,(ih (!d)).2.1,(ih (!d)).2.2]
    refine ⟨by omega,by omega,?_⟩
    by_cases h : n%2=1
    · rw [toggle,toggle,decide_eq_true h,decide_eq_false (by omega : ¬(n+1)%2=1)]
      cases d <;> decide
    rw [toggle,toggle,decide_eq_false h,decide_eq_true (by omega : (n+1)%2=1)]
    cases d <;> decide

theorem stage (n : Nat) :
    space (work n)=2388+12354*n ∧ Wander.time true (work n)=1776+9260*n ∧
    Wander.value true (work n)=toggle true n := by
  obtain ⟨a,_,v,t,_⟩ := Wander.algebra true warmup (line n)
  rw [work,a,v,t,show Wander.value true warmup=true by decide,
    (effects true n).1,(effects true n).2.1,(effects true n).2.2]
  exact ⟨rfl,rfl,rfl⟩

variable {x : Row} {i : Int} {d : Bool}

theorem Ready.raw (h : Ready x i d) : x i=d := by
  have z := (h 0).1.raw
  rwa [Int.sub_add_cancel] at z

theorem Ready.edit (h : Ready x i d) (b : Bool) : Ready (put x i b) i b := by
  intro n
  have z := (h n).write b
  rwa [Int.sub_add_cancel] at z

theorem Ready.go (h : Ready x i d) (n : Nat) :
    Ready (run x (9260*n)) (i-3094*↑n) (toggle d n) := by
  intro r
  have e := h (n+r)
  rw [append] at e
  have u := (e.go (u:=line n)).physical
  obtain ⟨a,b,c⟩ := effects d n
  rwa [a,b,c,show i-519-↑(12354*n:Nat)+↑(9260*n:Nat)=i-3094*↑n-519 by omega] at u

theorem Ready.steer (h : Ready x i d) :
    run x (hop d) (i-gap d)=(!d) ∧ run x 1776 (i-612)=d := by
  have y : Live x (i-519) d [.bare,.bare,.op .invert,.op .hold] := h 1
  have u := y.next.1.raw
  have v := y.next.next.1.raw
  rw [frame] at u
  rw [←Ruler.add,frame] at v
  rw [show Cmd.bare.ticks d=hop d by rfl,show Cmd.bare.apply d=(!d) by rfl,
    show Cmd.bare.space=1194 by rfl,show i-519-↑(1194:Nat)+519+↑(hop d)=i-gap d by
      cases d <;> simp [hop,gap] <;> omega] at u
  rw [show Cmd.bare.ticks d+Cmd.bare.ticks (Cmd.bare.apply d)=1776 by cases d <;> decide,
    show Cmd.bare.apply (Cmd.bare.apply d)=d by cases d <;> decide,show Cmd.bare.space=1194 by rfl,
    show i-519-↑(1194:Nat)-↑(1194:Nat)+519+↑(1776:Nat)=i-612 by omega] at v
  exact ⟨u,v⟩

theorem Ready.route (h : Ready x i d) (n : Nat) :
    let j := i-3094*↑n
    let u := toggle d n
    let y := run x (9260*n)
    y j=u ∧ run y (hop u) (j-gap u)=(!u) ∧ run y 1776 (j-612)=u :=
  ⟨(h.go n).raw,(h.go n).steer⟩

theorem Ready.causal (h : Ready x i d) (b : Bool) (n : Nat) :
    let j := i-3094*↑n
    let u := toggle b n
    let y := run (put x i b) (9260*n)
    y j=u ∧ run y (hop u) (j-gap u)=(!u) ∧ run y 1776 (j-612)=u :=
  (h.edit b).route n

end Rule30.Grid.Revisit.PhaseCounter.Delay.Rate.Rank
