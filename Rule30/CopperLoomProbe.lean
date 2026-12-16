import Rule30.CopperLoomMasks

/-! At tick ten one raw bit holds AND. The optional change is a causal diagnostic on a separate orbit. -/
namespace Rule30.Copper.Loom
open Rotor.Front.Pair.Compass hiding bit base clock
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

variable {x : Row} {k m : Nat} {a b c : Bool}

/-- The literal two-input decision is at this position ten ticks after installation. -/
def contact (k : Nat) := base k+10
def change (x : Row) (k : Nat) (c : Bool) :=
  if c then Copy.flip (run x 10) (contact k) else run x 10
def output (a b c : Bool) := (a && b) ^^ c
def amended (a b c : Bool) := evolve (stamp a b) 10 ^^^ (2^57*c.toNat)
def column (x : Row) (k : Nat) (c : Bool) :=
  splice (trace x 2) (trace (change x k c) 2) 10

theorem direct (x : Row) (k : Nat) : column x k false=trace x 2 := by
  funext t
  rw [column,splice]
  split
  · rfl
  rw [trace,change,if_neg (by decide),←run_add,Nat.add_sub_of_le (by omega),trace]

theorem Pad.lowerAt (h : Pad x k a b) (c : Bool) :
    Base (change x k c) (base k) 8 := by
  intro j l
  have u := Cut.baseRun h.lower 10 j (by omega)
  rw [change]
  split
  · rw [Copy.flip,if_neg (by unfold contact;omega),u]
    exact same (by omega)
  rw [u]
  exact same (by omega)

theorem Pad.updated (h : Pad x k a b) (c : Bool) :
    Has (change x k c) (base k-47) 80 (amended a b c) := by
  intro i l
  have z := (h.packet.after 10 (m:=80) (by decide)) i l
  rw [show base k-57+↑(10:Nat)=base k-47 by omega] at z
  rw [amended,Nat.testBit_xor,z]
  cases c
  · simp [change]
  rw [change,if_pos rfl,Copy.flip,show true.toNat=1 by rfl,Nat.mul_one,Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by unfold contact at *;omega),Bool.xor_true]
  rw [decide_eq_false (by unfold contact at *;omega),Bool.xor_false]

theorem Pad.raw (h : Pad x k a b) : run x 10 (contact k)=(a && b) := by
  have z := (h.packet.after 10 (m:=80) (by decide)) 57 (by decide)
  rw [show base k-57+↑(10:Nat)+↑(57:Nat)=contact k by unfold contact;omega] at z
  rw [←z];cases a <;> cases b <;> decide +kernel

theorem Pad.early (h : Pad x k a b) (l : 0<k) (c : Bool) {t : Nat} (u : t<33) :
    column x k c t=clock t := by
  rw [column,splice]
  split
  · rw [trace,Cut.baseRun h.lower t _ (by unfold base;omega),clock]
    exact same (by unfold base;omega)
  rw [trace,Cut.baseRun (h.lowerAt c) (t-10) _ (by unfold base;omega),clock]
  exact same (by unfold base;omega)

end Rule30.Copper.Loom
