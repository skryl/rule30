
import Rule30.CompassQueueBinaryDrift
import Rule30.CompassQueueFour

/-!
A direct geometric bound for every Fast clock whose seed has
a periodic western tail. Neither the period's value nor the
configuration east of the tail is restricted.
-/
namespace Rule30.Copper.GuardCone
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age elapsed)
open Queue.Flare.Focus.Path (state live)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

structure West (x : Row) (a : Int) (d : Nat) : Prop where
  pos : 0<d
  cycle : ∀i<a, x i=x (i-↑d)

theorem encoded (e : Encoding) (w : Word) :
    West (e.row w) (e.start w) e.left.bits.length := by
  refine ⟨e.left.positive,?_⟩
  intro i h
  rw [Encoding.row,if_pos h,Encoding.row,if_pos (by omega),Period.read,Period.read,
    show (e.start w-(i-↑e.left.bits.length)-1).toNat=
      (e.start w-i-1).toNat+e.left.bits.length by omega]
  congr 2
  exact (Nat.add_mod_right _ _).symm

variable {x : Row} {a : Int} {d : Nat} {c : Clock}

theorem West.drift (h : West x a d) :
    Queue.Binary.Drift.West x (a-↑d-1) ↑d := by
  refine ⟨by have := h.pos;omega,?_⟩
  intro i l
  rw [h.cycle (i+↑d) (by omega),Int.add_sub_cancel]

theorem West.bound (h : West x a d) {t : Nat} {i : Int}
    (e : Rightmost (frame x t) x i) : a≤i+↑d+2*↑t := by
  have z := Queue.Binary.Drift.rightmost h.drift e
  omega

theorem West.tap (h : West c.x a d) (j : Nat) :
    a≤c.tap j+↑d+2*↑(c.P*2^j) := h.bound (t:=c.P*2^j) (c.change j)

theorem West.head (h : West c.x a d) (j : Nat) :
    a≤c.tap (j+1)+↑d+4*↑(c.P*2^j) := by
  have g := h.tap (c:=c) (j+1)
  rw [Nat.pow_succ,←Nat.mul_assoc] at g
  omega

end Rule30.Copper.GuardCone
