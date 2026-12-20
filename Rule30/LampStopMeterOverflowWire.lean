import Rule30.LampStopMeterOverflowQuint
import Rule30.LampStopQuintWireLoop

/-!
One ordinary orbit now has two recurring computations. The first
three-bit result drives the second register via a single raw cell.
Thereafter every generated binary instruction is consumed by that
register to update its state for the next instruction.
-/
namespace Rule30.Grid.Revisit.Visit.Three.Overflow
open LampStop.Quint
open HiddenTile.Restart (Past)
open Ruler (frame)
set_option maxHeartbeats 13000000
set_option maxRecDepth 12000
set_option Elab.async false

namespace Coupling

def boot (c : Choice) := c.ticks+90
def send (c : Choice) (k : Nat) := c.bit k ^^ c.accept
def launch (c : Choice) (j : Int) (y : Row) (k : Nat) :=
  mount c (j+36) (Pin.prepare y (j+36) Pin.route) k
def changed (c : Choice) (j : Int) (y : Row) (k : Nat) (e : Bool) :=
  edited (launch c j y k) (j+36) e

theorem receive (c : Choice) (j : Int) (y : Row) (k : Nat) (e : Bool) :
    Fits (run (changed c j y k e) (boot c-5)) j (face j (branch (send c k ^^ e)) y) := by
  have a := duration c
  have h : Pin.Inlet (run (changed c j y k e) (c.ticks-5)) (j+36)
      (Pin.prepare y (j+36) Pin.route) (send c k ^^ e) := by
    rw [send,show (c.bit k ^^ c.accept ^^ e)=(c.bit k ^^ e ^^ c.accept) by
      cases c.bit k <;> cases c.accept <;> cases e <;> decide]
    exact Overflow.port c (j+36) _ k e
  have w := Pin.convert h
  rwa [←run_add,show c.ticks-5+90=boot c-5 by unfold boot;omega,
    show j+36-36=j by omega] at w

theorem start (c : Choice) (j : Int) (y : Row) (k : Nat) :
    Fits (run (launch c j y k) (boot c)) j (face j (branch (send c k)) y) := by
  have h := receive c j y k false
  rwa [changed,unchanged,←run_add,Nat.add_sub_of_le (by unfold boot;omega : 5≤boot c),
    Bool.xor_false] at h

theorem west {y : Row} {b j : Int} (p : Past y b) (h : b≤j-13) (c : Choice) (k : Nat) :
    Past (launch c j y k) (b-360-4*↑c.ticks) := by
  have r : Past (Pin.prepare y (j+36) Pin.route) (b-360) := by
    have z := Merge.west p (j+36) Pin.route (by rw [show Pin.route.length=3 from rfl];omega)
    rw [show Pin.route.length=3 from rfl] at z
    intro i l
    rw [Pin.prepare,if_pos (by omega)]
    exact z _ (by omega)
  have g := duration c
  intro i l
  rw [launch,mount,if_pos (by omega)]
  exact r.underneath (j:=j+36) (by omega) c.pilot c.ticks i l

theorem east (c : Choice) (j : Int) (y : Row) (k : Nat) (i : Int) (l : j+74<i) :
    launch c j y k (i+20)=launch c j y k i := by
  rw [launch,mount,mount,if_neg (by omega),if_pos (by omega),
    if_neg (by omega),if_pos (by omega),wind,wind,phaseBit,phaseBit,
    show (i+20-(j+36+38)-1).toNat%20=(i-(j+36+38)-1).toNat%20 by omega]

theorem independent (c : Choice) (j : Int) (y : Row) (k v : Nat) (i : Int)
    (a : i≠j+37) (b : i≠j+39) (d : i≠j+41) :
    launch c j y k i=launch c j y v i :=
  Overflow.independent _ _ _ _ _ _ (by omega) (by omega) (by omega)

open Wire.Stream (Feed)

def stream (c : Choice) (f : Feed) (k : Nat) :=
  launch c 0 (Wire.Stream.stock f 0 0) k

theorem begins (c : Choice) (f : Feed) (k : Nat) :
    Wire.Stream.Ready (run (stream c f k) (boot c)) f 0 0 (send c k) :=
  start c 0 (Wire.Stream.stock f 0 0) k

theorem joint (c : Choice) (f : Feed) (k : Nat) :
    let x := stream c f k
    Runs (axis x 36) k ∧
    (∀t,fires (frame (axis x 36) t) ↔ t%98304=0) ∧
    (∀n,run x (boot c+522*n) (-208*↑n-4)=Wire.Stream.value f 0 (send c k) n ∧
      run x (boot c+(522*n+42)) (-208*↑n-30)=(Wire.Stream.value f 0 (send c k) n ^^ (f n).operand)) := by
  have h := (installed c (0+36) (Pin.prepare (Wire.Stream.stock f 0 0) (0+36) Pin.route) k).aligned
  refine ⟨h.runs,h.exact,?_⟩
  intro n
  rw [run_add,run_add (stream c f k)]
  simpa only [Int.zero_sub,Int.neg_mul,Nat.zero_add] using Wire.Stream.command (begins c f k) n

theorem forced (c : Choice) (f : Feed) (k n : Nat) (d : Bool) :
    let x := stream c f k
    let y := HiddenTile.Relay.put (run x (boot c+(522*n+42))) (-208*↑n-30) d
    Wire.Stream.Ready (run y 480) f (n+1) (-208*↑(n+1:Nat))
      (Wire.response (f n).table (Wire.Stream.value f 0 (send c k) n) d) := by
  have h := Wire.Stream.redirect (begins c f k) n d
  rw [Wire.forced,←run_add,Nat.zero_add,show 0-208*(n:Int)-30= -208*↑n-30 by omega,
    show 0-208*(n:Int)-208= -208*↑(n+1:Nat) by omega] at h
  exact h

end Coupling
end Rule30.Grid.Revisit.Visit.Three.Overflow
