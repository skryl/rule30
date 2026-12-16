import Rule30.DoubleTapePentRadixCommandsRotation
import Rule30.DoubleTapePentRadixSevenRestart

/-! Each of the three candidate contacts has the same full strict
western row every time. The only variable command cell is the high
bit. Clearing that bit alone consumes the live 1, as does clearing
its producer on the preceding turn. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Commands
open Hub (first second third replace)
open Fir (view)

theorem Slot.west {x y : Row} {z j : Int} {i : Value}
    (g : Slot x z y i) (h : j<z) :
    x j=batch (Opcode.key false::Opcode.trail) y (j-(z+1)) := by
  have a := Opcode.Active.code g false (j-(z+1)) (by omega)
  rwa [replace,if_neg (by omega),view,show z+1+(j-(z+1))=j by omega] at a

theorem Issued.high {x y : Row} {z : Int} {b : Bool} (g : Issued x z y b) :
    Rule30.Packet.Has x (z-18) 19 (Opcode.key true) ↔ b=true := by
  constructor
  · intro h
    have a := h 18 (by decide)
    rw [show z-18+↑(18:Nat)=z by omega,g.bit] at a
    exact a.symm
  rintro rfl
  exact g.command

namespace Rotation

def low (x : Row) (q : Index) := replace (run x (date q)) (place q) false
def clearOutput (x : Row) (q : Index) := replace (run x (writeDate q)) (writePlace q) false
def remaining (q : Index) := 9048-1326*q.val
def returning (q : Index) := 3759-1326*q.val

variable {x : Row} {n : Nat} {i : Value} {q : Index}

theorem west (g : Ready x rules n i) (r : Index) (j : Int) (h : j<place r) :
    run x (date r) j=batch (Opcode.key false::Opcode.trail) (suffix r) (j-(place r+1)) := by
  have a := g.round
  rw [deck] at a
  rcases (by decide : ∀u : Index,u=0 ∨ u=1 ∨ u=2) r with rfl|rfl|rfl
  · exact a.one.west h
  · exact a.two.west h
  exact a.three.west h

theorem Live.identical (g : Live x) (k l : Nat) (r : Index) (j : Int) (h : j<place r) :
    run x (period*k+date r) j=run x (period*l+date r) j := by
  rw [run_add,run_add]
  exact (west (g.ready k) r j h).trans (west (g.ready l) r j h).symm

theorem Live.high (g : Live x) (k : Nat) (r : Index) :
    Rule30.Packet.Has (run x (period*k+date r)) (place r-18) 19 366651 ↔ cursor k=r := by
  exact (g.contact k r).high.trans beq_iff_eq

theorem consumed (g : Ready x rules n (code q)) :
    Ready (run (low x q) (remaining q)) rules (n+1) 4 := by
  rcases (by decide : ∀u : Index,u=0 ∨ u=1 ∨ u=2) q with rfl|rfl|rfl
  · have h := (g.round.editOne false).returns
    rwa [←run_add] at h
  · have h := (g.round.editTwo false).returns
    rwa [←run_add] at h
  have h := (g.round.editThree false).returns
  rwa [←run_add] at h

theorem suppressed (g : Ready x rules n i) (h : Seven.update (rules n) i=code q) :
    Ready (run (clearOutput x q) (returning q)) rules (n+1) 4 := by
  let j := Seven.update (rules n) i
  rcases (by decide : ∀u : Index,u=0 ∨ u=1 ∨ u=2) q with rfl|rfl|rfl
  · have a := g.save false (second j) (third j)
    unfold j at a
    rwa [Seven.saved,Opcode.firstOnly g.round.output,←run_add,h] at a
  · have a := g.save (first j) false (third j)
    unfold j at a
    rwa [Seven.saved,g.round.output.middle,←run_add,←run_add,h] at a
  have a := g.save (first j) (second j) false
  unfold j at a
  rwa [Seven.saved,Seven.transfer,g.round.output.secondRow,←run_add,h] at a

theorem Live.suppressed (g : Live x) (k : Nat) :
    Ready (run (clearOutput (orbit x k) (cursor (k+1))) (returning (cursor (k+1))))
      rules (k+1) 4 := by
  apply Rotation.suppressed (g.ready k)
  rw [advance]
  exact (by decide : ∀r : Index,Seven.update (rules 0) (code r)=code (next r)) _

theorem emptyScan (g : Ready x rules n 4) (r : Index) :
    Issued (run x (date r)) (place r) (suffix r) false := by
  have h := g.scan
  rw [IssuedScan,deck] at h
  rcases (by decide : ∀u : Index,u=0 ∨ u=1 ∨ u=2) r with rfl|rfl|rfl
  · exact h.one
  · exact h.two
  exact h.three

end Rotation
end Rule30.HiddenTile.Holly.Home.Radix.Commands
