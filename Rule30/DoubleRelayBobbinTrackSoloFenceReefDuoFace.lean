import Rule30.DoubleRelayBobbinTrackSoloFenceReefDuo

/-! One-hot raw command triples, literal one- or two-bit writes, and return of those writes on a single column. The first symbol selects the true appendant length. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Duo
open Packet
abbrev Word := List Bool

/-- The length-leading code. The zero leaf has no second digit. -/
def parse (q b : Bool) : Word := if q then [true,b] else [false]
def instruction (q b : Bool) : Word := [!q,q && b,q && !b]

def command (x : Row) (d : Int) : Word :=
  [run x 1 (d+10),run x 6 (d+11),run x 13 (d+6)]

def issue (x : Row) (d : Int) : Word :=
  parse (run x 24 (d-3)) (run x 36 (d-5))

def consume (x : Row) (d : Int) : Word :=
  parse (run x 20 (d+1)) (run x 22 (d+1))

variable {x : Row} {d : Int} {q b : Bool}

theorem pick (h : Ready x d q b) :
    run x 1 (d+10)=(!q) ∧ run x 1 (d+12)=(q && !b) := by
  have a := h.packet.after (m:=13) 1 (by decide) 9 (by decide)
  have g := h.packet.after (m:=13) 1 (by decide) 11 (by decide)
  rw [show d+↑(1:Nat)+↑(9:Nat)=d+10 by omega] at a
  rw [show d+↑(1:Nat)+↑(11:Nat)=d+12 by omega] at g
  rw [←a,←g]
  cases q <;> cases b <;> decide +kernel

theorem heads (h : Ready x d q b) : command x d=instruction q b := by
  have m := (register (turn h)).2.2
  rw [Bool.not_not,show d-3+14=d+11 by omega] at m
  have a := (pick (cycle12 h)).2
  rw [←run_add,show d-6+12=d+6 by omega] at a
  rw [command,(pick h).1,m,show 13=12+1 by rfl,a];rfl

theorem sent (h : Ready x d q b) :
    run x 24 (d-3)=q ∧ run x 36 (d-5)=(q && b) := by
  have a := (register (move h 2)).1
  have g := (register (move h 3)).2.1
  rw [show d-6*↑(2:Nat)+9=d-3 by omega] at a
  rw [show d-6*↑(3:Nat)+13=d-5 by omega] at g
  exact ⟨a,g⟩

theorem written (h : Ready x d q b) : issue x d=parse q b := by
  rw [issue,(sent h).1,(sent h).2]
  cases q <;> rfl

/-- At one fixed column the two generated bits return as the
length symbol q and its conjunction with b. -/
theorem voltage (h : Ready x d q b) :
    run x 20 (d+1)=q ∧ run x 22 (d+1)=(q && b) := by
  have g := (turn (cycle12 h)).packet
  rw [←run_add,show d-6-3=d-9 by omega] at g
  have a := g.after (m:=11) 2 (by decide) 8 (by decide)
  have y := g.after (m:=7) 4 (by decide) 6 (by decide)
  rw [←run_add,show d-9+↑(2:Nat)+↑(8:Nat)=d+1 by omega] at a
  rw [←run_add,show d-9+↑(4:Nat)+↑(6:Nat)=d+1 by omega] at y
  rw [show 20=12+6+2 by rfl,show 22=12+6+4 by rfl,←a,←y]
  cases q <;> cases b <;> decide +kernel

theorem received (h : Ready x d q b) : consume x d=parse q b := by
  rw [consume,(voltage h).1,(voltage h).2]
  cases q <;> rfl

end Duo

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
