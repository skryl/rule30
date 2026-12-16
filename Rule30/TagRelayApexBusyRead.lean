import Rule30.TagRelayApexBusySource
import Rule30.TagRelayApexBusyRetry

/-! Independent observations of heads and writes. The pair of actual
message cells 163 and 174 is high together just when a second delivery
is requested on the following visit. -/
namespace Rule30.TagRelay.Apex.Busy
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Siren (flag encode after)
open Rule30.Packet (Has)
open Fir (view)
set_option maxHeartbeats 3000000

def reading (x : Row) : Nat → Bool := fun j => if j<38 then x (158+↑j) else false
def sample (x : Row) (n : Nat) := reading (run x (visit*n+16922))
def expected (i : Nibble) := fun j => if j<38 then (message i).testBit j else false

def ticket (q : Nat → Bool) := q 5 && q 16
def head (q : Nat → Bool) : Word :=
  if !q 0 && q 12 then [] else if ticket q then flag
  else [q 1 && q 28,false,false,false]

def appendant (q : Nat → Bool) : Word :=
  if ticket q then flag++flag else if q 0 && q 2 then flag
  else if q 1 && q 14 then encode [true,false] else []

def waiting (q : Nat → Bool) := !q 0 && q 4

variable {i : Nibble} {x y : Row}

theorem values (g : Ready x (step.issue spins y) i) :
    reading (run x 16922)=expected i := by
  funext j
  rw [reading,expected]
  split
  · have a := (received g).2 _ ‹j<38›
    rw [view,Int.zero_add] at a
    exact a.symm
  rfl

theorem samples (g : Prepared x i) (n : Nat) :
    sample x n=expected (position i n) := by
  rw [sample,run_add]
  exact values (launch (ready g n))

theorem tables (i : Nibble) (h : i∈labels) :
    head (expected i)=Siren.Source.consumed (refer i) ∧
    appendant (expected i)=Siren.Source.emitted (refer i) ∧
    (waiting (expected i)=true ↔ refer i=Siren.queued) ∧
    (ticket (expected i)=true ↔ refer i=5) := by decide +revert +kernel

theorem read (g : Prepared x i) (h : i∈seeds) (n : Nat) :
    head (sample x n)=(current i n).tape.take 4 ∧
    (current i (n+1)).tape=(current i n).tape.drop 4 ++ appendant (sample x n) ∧
    (waiting (sample x n)=true ↔ (current i n).tape=encode [false] ++ flag) ∧
    (ticket (sample x n)=true ↔ requested i n) := by
  have a := Siren.Source.invariant (selected h) n
  obtain ⟨u,v,p,d⟩ := tables _ (stays i (listed h) n)
  rw [samples g,u,v,p,d,requested,current,current,translated h,Siren.stored a,
    Siren.flag_iff (selected h),a.front]
  have e : Siren.Source.current (refer i) (n+1)=after (Siren.Source.current (refer i) n) 4 := by
    rw [Siren.Source.current,Siren.Source.current,Nat.mul_succ,Rotor.Front.Pair.Compass.Siren.add]
  rw [e,a.pop]
  simp

theorem receipt (g : Prepared x i) (h : i∈seeds) (dense : Bool) (t : Nat) :
    Beacon.found false dense x t ↔
      ∃n,t=visit*(n+1)+2109 ∧
        run x (visit*n+16922) 163=true ∧ run x (visit*n+16922) 174=true := by
  rw [detected g h]
  apply exists_congr
  intro n
  rw [←(read g h n).2.2.2,ticket,Bool.and_eq_true]
  rfl

theorem physical : ∃e : Encoding,∀i : Nibble,i∈seeds →
    (∀n,head (sample (e.row (input i)) n)=(current i n).tape.take 4 ∧
      (current i (n+1)).tape=(current i n).tape.drop 4 ++ appendant (sample (e.row (input i)) n)) ∧
    (∀n,Has (run (e.row (input i)) (visit*n+1683)) (-784) 4
        (if (current i n).tape.take 4=flag then 6 else if position i n=ordinary then 1 else 0)) ∧
    (∀dense t,Beacon.found false dense (e.row (input i)) t ↔
        ∃n,t=visit*(n+1)+2109 ∧ requested i n) ∧
    (∀dense,(∃t,Beacon.found false dense (e.row (input i)) t) ↔
        Siren.Source.halts (refer i)) := by
  obtain ⟨e,g⟩ := encoding
  refine ⟨e,fun i h => ?_⟩
  have a := g i h
  exact ⟨fun n => ⟨(read a h n).1,(read a h n).2.1⟩,
    fun n => (attempt a h n).1,detected a h,detects a h⟩

end Rule30.TagRelay.Apex.Busy
