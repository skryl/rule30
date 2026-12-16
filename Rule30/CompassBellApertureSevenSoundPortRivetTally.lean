import Rule30.CompassBellApertureSevenSoundPortRivetReefSignal
import Rule30.WatchHeadCanalMeterThirteenCycle

/-! Two independent optional zeros, followed by a conditional
singleton. The cycle (0,1,01) on a00b1 halts on unequal inputs.
The head at command six is the exclusive or of the inputs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Tally
open Compass.Pulse (Word)
open Flare.Focus.Path (state plus)
open Meter.Thirteen.Cycle (program)

abbrev Data := Bool × Bool
def unequal (p : Data) := p.1 ^^ p.2
def input (p : Data) : Word := [p.1,false,false,p.2,true]
def current (p : Data) := state program (input p)
def halt (p : Data) := Halts CTS.next CTS.halted (CTS.initial program (input p))
def turn (j : Nat) := 7+3*j
def Covers (p : Data) (k : Nat) := k≤8 ∨ unequal p=false
def track (b : Bool) : Word := if b then [true] else [false,true]

variable {p : Data}

theorem tapeSix (p : Data) : (current p 6).tape=track (unequal p) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem generated (p : Data) : (current p 7).tape=[!unequal p] := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem cycle (h : unequal p=false) (j : Nat) :
    (current p (turn j)).tape=[true] ∧ (current p (turn j+1)).tape=[true] ∧
      (current p (turn j+2)).tape=[false,true] := by
  have g : current p (turn j)=current (false,false) 7 := by
    induction j with
    | zero =>
      rcases p with ⟨a,b⟩
      cases a <;> cases b <;> first | rfl | contradiction
    | succ j ih =>
      rw [show turn (j+1)=turn j+3 by unfold turn;omega,current,state,plus]
      change iterateSource CTS.next (current p (turn j)) 3=_
      rw [ih]
      rfl
  have f (k : Nat) : current p (turn j+k)=iterateSource CTS.next (current p (turn j)) k :=
    plus _ _ _
  rw [f 1,f 2,g]
  exact ⟨rfl,rfl,rfl⟩

theorem continuing (h : unequal p=false) (k : Nat) : ¬CTS.halted (current p k) := by
  by_cases l : k<7
  · have z : ∀u v : Bool,∀i : Fin 7,(current (u,v) i.val).tape≠[] := by decide +kernel
    exact z p.1 p.2 ⟨k,l⟩
  let j := (k-7)/3
  have a := cycle h j
  have f : k=turn j ∨ k=turn j+1 ∨ k=turn j+2 := by unfold turn j;omega
  unfold CTS.halted
  rcases f with e|e|e
  · rw [e,a.1];decide
  · rw [e,a.2.1];decide
  rw [e,a.2.2];decide

theorem terminal (h : unequal p=true) :
    CTS.halted (current p 8) ∧ ∀k<8,¬CTS.halted (current p k) := by
  have a : ∀u v : Bool,∀i : Fin 8,(current (u,v) i.val).tape≠[] := by decide +kernel
  refine ⟨?_,fun k l=>a p.1 p.2 ⟨k,l⟩⟩
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> first | rfl | contradiction

theorem outcome (p : Data) : halt p ↔ unequal p=true := by
  constructor
  · rintro ⟨k,v⟩
    cases g : unequal p with
    | false => exact False.elim (continuing g k v)
    | true => rfl
  exact fun g=>⟨8,(terminal g).1⟩

end Tally

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
