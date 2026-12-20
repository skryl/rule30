import Rule30.BobbinLogicReturnCompareRaw
import Rule30.BobbinLogicReel

/-! A two-bit comparison that rewrites a third, independent population
on every match. Both flanks can enclose arbitrary later source data.
One row of the register stores 0 or 2 depending on the observed bit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted
open Tail.Mirror (Over West East shift select)
open Drift (Sends)
open Reel (ticks)
set_option Elab.async false

def cell (d : Digit) : Tape :=
  let k := (d+2).val
  List.replicate k 2 ++ [0] ++ List.replicate (5-k) 2

def hide (u : Tape) := u.flatMap cell
def wrap (v : Tape) := Compare.place (Compare.place v 2) 2

theorem west (u : Tape) : Over West (hide u) := by
  intro i h
  obtain ⟨d,_,e⟩ := List.mem_flatMap.mp h
  exact (show ∀d i,i∈cell d → West i by decide +kernel) d i e

theorem east (v : Tape) : Over East (wrap v) := by
  intro i h
  obtain ⟨d,_,e⟩ := List.mem_flatMap.mp h
  exact (show ∀d i,i∈Compare.packet 2 d → East i by decide +kernel) d i e

theorem reveal (u : Tape) : Sends [2,2] (hide u) [2,2] u := by
  induction u with
  | nil => exact Sends.empty _
  | cons d u ih =>
    have a : Sends [2,2] (cell d) [2,2] [d] := by
      apply Reel.sound
      exact (show ∀d,Reel.check [2,2] (cell d) [2,2] [d]=true by decide +kernel) d
    exact a.join ih

theorem carry (v : Tape) (q : Digit) : send q (Compare.place v 2)=⟨q,v.map (shift q)⟩ := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [Compare.place,List.flatMap_cons,send.append,←Compare.place]
    have a := (show ∀d q,send q (Compare.packet 2 d)=⟨q,[shift q d]⟩ by decide +kernel) d q
    rw [a]
    exact congrArg (pre [shift q d]) ih

theorem uncover (v : Tape) (q : Digit) : Sends [2,q] (wrap v) [2,q] (v.map (shift q)) :=
  (Sends.row (Compare.generate (Compare.place v 2) 2)).thenRun (Sends.row (carry v q))

theorem clear (v : Tape) : Sends [2,2] (wrap v) [2,2] v := by
  have a := uncover v 2
  rw [show shift 2=id by funext i;decide +revert,List.map_id] at a
  exact a

def mark (b : Bool) : Digit := if b then 2 else 0
def trace (b : Bool) : Tape := [0,mark b]
def putL : Bool → Tape
  | false => [2,2,2,3,3,3]
  | true => [3,3,3]
def putR : Bool → Tape
  | false => [3,3,2,2]
  | true => [3,3]

def mid (u : Tape) (d : Digit) (n : Nat) (v : Tape) := u ++ ticks d n ++ v

theorem two {u v : Tape} {p : Digit} (h : Sends [2,2] u [2,p] v) :
    turns ⟨2,u⟩ 2=⟨p,v⟩ := by
  have g := Scale.closes (p:=2) (q:=p) (a:=u) (i:=[2,2]) (by rw [h.1];rfl)
  rw [h.2] at g
  exact g

theorem test (a b : Bool) (u v : Tape) (n : Nat) :
    turns ⟨2,mid (hide u++putL a) 0 n (putR b++wrap v)⟩ 2=
      ⟨select a b,mid u (mark a) n (v.map (shift (select a b)))⟩ := by
  have x : Sends [2,2] (putL a) (trace a) [] := by cases a <;> exact ⟨rfl,rfl⟩
  have y : Sends (trace a) [0] (trace a) [mark a] := by cases a <;> exact ⟨rfl,rfl⟩
  have z : Sends (trace a) (putR b) [2,select a b] [] := by
    cases a <;> cases b <;> exact ⟨rfl,rfl⟩
  apply two
  have h := (((reveal u).join x).join (Reel.copies y n)).join (z.join (uncover v (select a b)))
  simpa only [mid,List.nil_append,List.append_nil] using h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted
