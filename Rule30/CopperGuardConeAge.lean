import Rule30.CopperGuardConeSpeed

/-!
The raw Binary head always obeys the bound, including a test at
the empty launch. So does the nonempty original radix-eight head,
and every radix-four high. The single low radix-four suffix has no
margin in this argument.
-/
namespace Rule30.Copper.GuardCone
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body elapsed)
open Queue.Flare.Focus.Path (state live)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

variable {c : Clock} {n j : Nat} {w : Word}

theorem binary (e : c.E+n=age j w) : Ready c (j+1) n := by
  have b := Nat.mul_le_mul_left (2^j) (Nat.le_add_left 5 (2*body w))
  rw [Ready,e,age,Nat.pow_succ]
  omega

theorem high {v : Word} (e : c.E+n=age j (true::v)) :
    9*2^(j+1)≤2*(c.E+n) := by
  have l : 9≤2*body (true::v)+5 := by rw [Queue.Binary.body];simp [Bool.toNat];omega
  have b := Nat.mul_le_mul_left (2^j) l
  rw [e,age,Nat.pow_succ]
  omega

theorem original {b : Bool} (e : c.E+n=Queue.launch j (b::w)) :
    Ready c (j+1) n := by
  have l : 5≤Queue.body (b::w)+1 := by rw [Queue.body];omega
  have z := Nat.mul_le_mul_left (2^j) l
  rw [Ready,e,Queue.formula,Nat.pow_succ]
  omega

theorem four (e : c.E+n=Queue.Four.age j w) (l : 2≤Queue.Four.body w) :
    Ready c (2*j) n := by
  have z := Nat.mul_le_mul_left (4^j) (by omega : 3≤Queue.Four.body w+1)
  rw [Ready,e,Queue.Four.age,Nat.pow_mul,show 2^2=4 by decide]
  omega

theorem fourHigh (e : c.E+n=Queue.Four.age j (true::w)) :
    Ready c (2*j) n :=
  four e (by rw [Queue.Four.body];simp [Bool.toNat])

theorem fourTwo {a b : Bool} (e : c.E+n=Queue.Four.age j (a::b::w)) :
    Ready c (2*j) n :=
  four e (by rw [Queue.Four.body,Queue.Four.body];omega)

theorem actual {p : Program} (e : c.E=age 0 w) (h : live p w j) :
    Ready c (j+1) (elapsed p w j) := binary (Queue.Binary.reaches e h).2.1

end Rule30.Copper.GuardCone
