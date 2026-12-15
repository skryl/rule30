import Rule30.MotorRippleStep

/-! Diagnostics at every phase. A single complemented cell on the
high branch creates the earlier marker by the next ten-tick boundary.
The unchanged part of the row can contain an arbitrary controller. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter.Ripple
open Packet (Has evolve agree)
open Loop (flipAt)

def tap (t : Fin 10) : Int :=
  match t.val with
  | 0 | 2 => 0
  | 1 | 4 => -1
  | 3 | 5 | 9 => 2
  | 6 | 7 => 1
  | _ => 3

def altered (y : Row) (d : Int) (t : Fin 10) :=
  flipAt true (d+tap t) (run y t.val)

def back (y : Row) (d : Int) (t : Fin 10) :=
  run (altered y d t) (10-t.val)

private def pos (t : Fin 10) := (20+tap t-↑t.val).toNat

private theorem bound : ∀ t : Fin 10, -↑t.val≤tap t ∧ tap t≤12-↑t.val := by
  decide +kernel

private theorem checked : ∀ t : Fin 10,
    agree 13 (evolve (evolve bed t.val ^^^ 2^pos t) (10-t.val)) afterLow=true := by
  decide +kernel

variable {x y : Row} {d : Int}

theorem flipped {n z k : Nat} (h : Has x d n z) :
    Has (flipAt true (d+↑k) x) d n (z ^^^ 2^k) := by
  intro i hi
  rw [Nat.testBit_xor,Nat.testBit_two_pow,h i hi,flipAt,Bool.true_and]
  congr 1
  exact decide_eq_decide.mpr (by omega)

theorem Guard.edit (g : Guard y d) (t : Fin 10) :
    Lead (run y 10) (back y d t) (d+1) := by
  obtain ⟨lo,hi⟩ := bound t
  apply reconnect _ _ g.out
  · intro i small
    rw [back,altered,show run y 10=run (run y t.val) (10-t.val) by
      rw [←run_add,show t.val+(10-t.val)=10 by omega]]
    apply light_cone
    intro j jl jh
    rw [flipAt,decide_eq_false (show j≠d+tap t by omega),Bool.and_false,Bool.xor_false]
  have a := flipped (k:=pos t) (g.after t.val (m:=33-2*t.val) (by omega))
  have b := (a.after (10-t.val) (m:=13) (by omega)).replace (Nat.le_refl _) (checked t)
  rwa [show d-20+↑t.val+↑(pos t)=d+tap t by unfold pos;omega,
    show d-20+↑t.val+↑(10-t.val:Nat)=d-10 by omega] at b

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter.Ripple
