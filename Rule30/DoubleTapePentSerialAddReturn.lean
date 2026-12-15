import Rule30.DoubleTapePentSerialAddWord
import Rule30.DoubleTapePentTable

/-!
One release and one return for an arbitrary number of columns.
The returning phase reports which carry, if any, is set. It is
available to the next stationary instruction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd
open Two.Feedback Routing.Op
open Five.Add (Column)
open Five.Guarded (after_after)
set_option Elab.async false

def enter (q : Register) := Pent.label (packet q)
def exit (q : Register) := Pent.decode (packet q)
theorem exits (q : Register) :
    (exit q=0 ↔ right q=true) ∧ (exit q=2 ↔ left q=true) ∧ (exit q=3 ↔ q=0) :=
  by decide +revert +kernel

namespace Layout

def margin (l : Layout) (n : Nat) := 404+l.drift*n
def period (l : Layout) (n : Nat) := 5836+l.cost*n
def make (l : Layout) (w : Word) (y : Row) :=
  unpack (l.tape w (Pent.supply (l.margin w.length) y))
def stage (l : Layout) (x : Row) (i : Nat) := l.advance i (port x 41)

def Installed (l : Layout) (w : Word) (x y : Row) (q : Register) :=
  Down x (l.make w y) ∧ Mode x (enter q)

variable {l : Layout} {w v : Word} {u : Column} {x y : Row} {q : Register} {k : Nat}

theorem schedule (l : Layout) (n : Nat) :
    533+l.ticks*n+(455+Quad.time (l.margin n))=l.period n ∧
    781+l.cells*n+(611+Quad.cells (l.margin n))=l.period n := by
  rw [l.lengths.1]
  unfold Quad.time Quad.cells margin period cost
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem make_pins (l : Layout) (w : Word) (a : Pins x k y) :
    Pins (l.make w x) (l.period w.length+k) (l.make w y) := by
  rw [show l.period w.length+k=779+(l.cells*w.length+(613+Quad.cells (l.margin w.length)+k))
    by have := (l.schedule w.length).2;omega]
  exact unpack.pins (l.tape_pins w (Pent.supply.pins _ a))

theorem Installed.start (a : l.Installed w x y q) :
    l.Live w (port x 41) (Pent.supply (l.margin w.length) y) q := by
  have z := release (y:=l.tape w (Pent.supply (l.margin w.length) y)) a.1 a.2
  rw [enter,unlabel] at z
  exact z

theorem Installed.column (a : l.Installed (v++u::w) x y q) :
    l.Trace u (l.stage x v.length) (l.tape w (Pent.supply (l.margin (v++u::w).length) y))
      (last v q) := a.start.column

theorem Installed.send (a : l.Installed w x y q) :
    Down (run x (l.period w.length)) y ∧
    Mode (run x (l.period w.length)) (exit (last w q)) := by
  have z := Pent.send (q:=exit (last w q)) (x:=l.stage x w.length) (d:=l.margin w.length) (y:=y)
    (by rw [exit,encode_decode];exact a.start.chain)
  dsimp only at z
  rw [stage,advance,at533,after_after,after_after,←Nat.add_assoc 533,←Nat.add_assoc 781,
    (l.schedule w.length).1,(l.schedule w.length).2,←Three.Cards.run_after] at z
  exact z

theorem Installed.branch (f : State → Register)
    (a : l.Installed w x ((table (fun s => enter (f s))).make (l.make v y)) q) :
    l.Installed v (run x (l.period w.length+6566)) y (f (exit (last w q))) := by
  rw [run_add]
  exact Pent.transfer (f:=fun s => enter (f s)) a.send.1 a.send.2

theorem Installed.next (a : l.Installed w x ((table (fun s => enter (if s=0 then 1 else 0))).make y) q) :
    Down (run x (l.period w.length+6566)) y ∧
    Mode (run x (l.period w.length+6566)) (enter (if right (last w q) then 1 else 0)) := by
  rw [run_add]
  simpa only [(exits (last w q)).1] using Pent.transfer
    (f:=fun s => enter (if s=0 then 1 else 0)) a.send.1 a.send.2

end Layout
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.SerialAdd
