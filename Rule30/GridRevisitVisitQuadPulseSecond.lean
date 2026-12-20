import Rule30.GridRevisitVisitQuadPulseShort

/-!
A finite blank-exterior experiment. The first Toffoli output selects a delay. The carried marker is then forcibly reset to the same low value in both executions. At a common later time, a fresh register reads the delay into an independent Boolean gate.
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

namespace Quad.Pulse.ShortGate
open Charge (answer)

def size (u : Nat) := 192+(span u+42)
def stock (u : Nat) (b c p q : Bool) := Switch.board b c (slot u (mount (target p q)))
def start (u j : Nat) := port (size u) j
def board (u j : Nat) (b c h p q : Bool) := deck (size u) j (stock u b c p q) h
def entry (u j : Nat) := date (rounds (size u) j)
def cut (u j : Nat) := start u j+192+span u
def endTime (u j : Nat) := entry u j+144+wait u
def edit (u j : Nat) (b c h p q z : Bool) :=
  set (board u j b c h p q) (start u j) (entry u j+46) 39 z

variable {x : Tape} {u n t : Nat} {z p q : Bool}

theorem literal (u j : Nat) (b c h p q : Bool) :
    let x := board u j b c h p q
    Rule30.run (row x) (entry u j+46) (↑(entry u j+46:Nat)-↑(start u j+39:Nat))=writeC h b c := by
  obtain ⟨_,_,_,v,_⟩ := Switch.physical (span u+42) j b c h (slot u (mount (target p q)))
  have y : location (contactDate (rounds (size u) j)) (start u j)-1=
      (↑(entry u j+46:Nat)-↑(start u j+39:Nat):Int) := by
    unfold location contactDate entry;omega
  rw [←y]
  exact v

theorem activated (u j : Nat) (b c h p q : Bool) :
    Ready (steps (board u j b c h p q) (endTime u j)) (cut u j) u (writeC h b c) p q := by
  obtain ⟨_,_,_,_,_,a,f⟩ := Switch.physical (span u+42) j b c h (slot u (mount (target p q)))
  rw [endTime,steps_add]
  exact clip (by omega) a f

theorem switched (u j : Nat) (b c h p q z : Bool) :
    Ready (steps (edit u j b c h p q z) (98+wait u)) (cut u j) u z p q := by
  obtain ⟨a,f⟩ := Switch.change (span u+42) j b c h z (slot u (mount (target p q)))
  rw [steps_add]
  exact clip (by omega) a f

theorem reports (v : Ready (steps x t) n u z p q) (l : 0<u) :
    steps x (t+53) (n+37)=z ∧
    steps x (t+54) (n+39)=answer z p q ∧
    (z=false → 3≤u → Running (steps x (t+60)) n (u-3) false) := by
  have g := v.test l
  rw [steps_add,steps_add x t 54,steps_add x t 60]
  refine ⟨g.key.trans (by simp),g.toffoli,?_⟩
  intro e p
  subst z
  exact v.retains p

theorem result (u j : Nat) (b c h p q : Bool) (l : 0<u) :
    let x := board u j b c h p q
    let t := endTime u j
    let n := cut u j
    let z := writeC h b c
    steps x (t+53) (n+37)=z ∧
    steps x (t+54) (n+39)=answer z p q ∧
    (z=false → 3≤u → Running (steps x (t+60)) n (u-3) false) :=
  reports (activated u j b c h p q) l

theorem assigned (u j : Nat) (b c h p q z : Bool) (l : 0<u) :
    let x := edit u j b c h p q z
    let t := 98+wait u
    let n := cut u j
    steps x (t+53) (n+37)=z ∧
    steps x (t+54) (n+39)=answer z p q ∧
    (z=false → 3≤u → Running (steps x (t+60)) n (u-3) false) :=
  reports (switched u j b c h p q z) l

end Quad.Pulse.ShortGate

end Rule30.Grid.Revisit.Visit
