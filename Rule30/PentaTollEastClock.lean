import Rule30.PentaTollEastChart

namespace Rule30.Penta.Toll.East
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Ruler (frame)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

/-! The same two western cells are presented to the control
tape on all six branches. -/

open Rotor.Front.Pair.Compass (bit)

theorem stock : ∀t : Fin 63,∀r : Fin 2,(evolve calm t.val).testBit (426+r.val)=
    bit (93+11*↑t.val+r.val) := by decide +kernel

theorem before : ∀t : Fin 63,∀r : Fin 2,(evolve calm t.val).testBit r.val=
    (clock t.val).testBit r.val := by decide +kernel

def pulseTrain : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | t+1,z,c => agree 2 z c && pulseTrain t (Plan.Packed.update 1 z) (c >>> 2)

theorem history (i : Branch) : pulseTrain (duration i) (jam i) (clock (delay i))=true :=
  by decide +revert +kernel

theorem train {n z c : Nat} (h : pulseTrain n z c=true) (t p : Nat)
    (l : t<n) (u : p<2) :
    (evolve z t).testBit p=(c >>> (2*t)).testBit p := by
  induction n generalizing t z c with
  | zero => omega
  | succ n ih =>
    rw [pulseTrain,Bool.and_eq_true] at h
    cases t with
    | zero =>
      have g := h.1
      rw [agree,beq_iff_eq] at g
      have y := congrArg (fun a => Nat.testBit a p) g
      simpa [Plan.Packed.ones_bit,Nat.testBit_and,u,evolve] using y
    | succ t =>
      rw [evolve,ih h.2 t (by omega),←Nat.shiftRight_add,show 2+2*t=2*(t+1) by omega]

theorem boundary (i : Branch) (t p : Nat) (l : t<duration i) (u : p<2) :
    (evolve (jam i) t).testBit p=(clock (delay i+t)).testBit p := by
  rw [train (history i) t p l u,clock,clock,←Nat.shiftRight_add,Nat.mul_add]

theorem fits (i : Branch) (j : label i≠0) :
    delay i=wait (label i) ∧ span i=426+Holly.Home.size (label i) ∧
    agree (span i) (join 1 426 (evolve calm (wait (label i))) (cover (label i)))
      (jam i)=true := by
  revert j;decide +revert +kernel

end Rule30.Penta.Toll.East
