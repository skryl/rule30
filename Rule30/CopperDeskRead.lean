import Rule30.CopperDeskInput

/-! Separate raw mismatch bits at ticks one and five, then one combined raw equality bit at tick 21. Optional edit only on a copy. -/
namespace Rule30.Copper.Desk
open Rotor.Front.Pair.Compass hiding bit base clock after
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

variable {x : Row} {k : Nat} {a b c d e : Bool}

def change (x : Row) (k : Nat) (e : Bool) :=
  if e then Copy.flip (run x 1) (base k+18) else run x 1

def column (x : Row) (k : Nat) (e : Bool) :=
  splice (trace x 2) (trace (change x k e) 2) 1

def output (a b c d e : Bool) :=
  (a == b) && ((c == d) ^^ (e && (c || d)))

def offset (a c d e : Bool) := if c || d then if e && a then 22 else 11 else 0

def amended (a b c d e : Bool) := evolve (stamp a b c d) 1 ^^^ (2^81*e.toNat)

theorem direct (x : Row) (k : Nat) : column x k false=trace x 2 := by
  funext t
  rw [column,splice]
  split
  · rfl
  rw [trace,change,if_neg (by decide),←run_add,Nat.add_sub_of_le (by omega),trace]

theorem Pad.updated (h : Pad x k a b c d) (e : Bool) :
    Has (change x k e) (base k-63) 126 (amended a b c d e) := by
  intro i l
  have z := (h.packet.after 1 (m:=126) (by decide)) i l
  rw [show base k-64+↑(1:Nat)=base k-63 by omega] at z
  rw [amended,Nat.testBit_xor,z]
  cases e
  · simp [change]
  rw [change,if_pos rfl,Copy.flip,show true.toNat=1 by rfl,Nat.mul_one,Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem Pad.lowerAt (h : Pad x k a b c d) (e : Bool) :
    Base (change x k e) (base k+5) 91 := by
  intro j l
  have u := Cut.baseRun h.lower 1 j (by omega)
  rw [change]
  split
  · rw [Copy.flip,if_neg (by omega),u]
    exact same (by omega)
  rw [u]
  exact same (by omega)

theorem Pad.raw (h : Pad x k a b c d) :
    run x 1 (base k+18)=(c ^^ d) ∧
    run x 5 (base k+13)=(a ^^ b) ∧
    run x 21 (base k+13)=output a b c d false := by
  have u := (h.packet.after 1 (m:=126) (by decide)) 81 (by decide)
  have v := (h.packet.after 5 (m:=118) (by decide)) 72 (by decide)
  have z := (h.packet.after 21 (m:=86) (by decide)) 56 (by decide)
  rw [show base k-64+↑(1:Nat)+↑(81:Nat)=base k+18 by omega] at u
  rw [show base k-64+↑(5:Nat)+↑(72:Nat)=base k+13 by omega] at v
  rw [show base k-64+↑(21:Nat)+↑(56:Nat)=base k+13 by omega] at z
  rw [←u,←v,←z]
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

end Rule30.Copper.Desk
