import Rule30.CompassBellExample

/-!
Three successive updates at the very same site distinguish all
five command classes. The first update is Bell's NOR gate. The
following two are read one and two rays lower. A fourth update
isolates the marked residue among all thirteen strobe residues.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Trio
open Ruler (frame)
open Pulse (Word)
open Plan (Target)
open HeadPilot (live)

abbrev Bits := Bool × Bool × Bool

def port (x : Row) : Bits :=
  (frame x 1 9,frame x 2 8,frame x 3 7)

def line (x : Row) (t : Nat) : Bits :=
  (run x (t+1) (↑t+10),run x (t+2) (↑t+10),run x (t+3) (↑t+10))

theorem physical (x : Row) (t : Nat) : port (frame x t)=line x t := by
  rw [port,←Ruler.add,←Ruler.add,←Ruler.add]
  simp only [line,frame,show 9+↑(t+1:Nat)=(↑t:Int)+10 by omega,
    show 8+↑(t+2:Nat)=(↑t:Int)+10 by omega,
    show 7+↑(t+3:Nat)=(↑t:Int)+10 by omega]

theorem first (x : Row) : (port x).1=gate x := rfl

def status (a : Bool) : Option Bool → Bits
  | none => (false,false,false)
  | some false => (false,a,!a)
  | some true => (a,!a,!a)

def head (v : Bits) : Option Bool :=
  if v.1 then some true
  else if v.2.1 then some v.2.2
  else if v.2.2 then some false else none

def marked (v : Bits) := v.1

theorem decode (a : Bool) (v : Option Bool) :
    head (status a v)=v ∧ (marked (status a v)=true ↔ a=true ∧ v=some true) := by
  cases v with
  | none => cases a <;> decide
  | some b => cases a <;> cases b <;> decide

def readAt (r t i : Nat) :=
  (Packet.evolve HeadPilot.word ((32*r+1+t)%26)).testBit i

def triple (r : Nat) : Bits := (readAt r 1 9,readAt r 2 8,readAt r 3 7)

theorem atSite (s t i : Nat) (b : i<150) :
    frame (live s) t (↑i)=readAt (s%13) t i := by
  rw [live,←Ruler.add,HeadPilot.upper _ i b,readAt]
  rw [show (32*s+1+t)%26=(32*(s%13)+1+t)%26 by omega]

theorem orbit (s : Nat) : port (live s)=triple (s%13) := by
  exact Prod.ext (atSite s 1 9 (by decide))
    (Prod.ext (atSite s 2 8 (by decide)) (atSite s 3 7 (by decide)))

theorem table (a : Bool) (h : Option Bool) : triple (label a h)=status a h := by
  cases h with
  | none => decide +revert +kernel
  | some b => decide +revert +kernel

theorem command (p : Target) (z j : Nat) (w : Word) :
    port (row p z j w)=status (armed p j) w.head? := by
  rw [row,orbit,residue,table]

theorem state {p : Target} {z : Nat} {c : CTS.Config p.prog} {x : Row}
    (h : State p z c x) :
    head (port x)=c.tape.head? ∧ (marked (port x)=true ↔ p.marked c) := by
  refine ⟨?_,output h⟩
  obtain ⟨j,_,rfl⟩ := h
  rw [command]
  exact (decode ..).1

end Rule30.Rotor.Front.Pair.Compass.Bell.Trio
