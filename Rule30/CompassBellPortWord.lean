import Rule30.CompassBellPortCode
import Rule30.CompassBellWord

/-!
The terminal now depends on the final slot parity. Every surviving
nonempty word still advances to its suffix at the first clearance
of the next six-bit block.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port
open Pulse (Word)
open Plan (Target)

def body (p : Target) (z : Nat) : Nat → Word → Nat
  | j, [] => terminal z j
  | j, b::w => digit p j b w.head? + 64*body p z (j+1) w

def launch (p : Target) (z j : Nat) (w : Word) :=
  unit j*(body p z j w+1)

variable (p : Target) (z j : Nat) (b : Bool) (w : Word)

theorem shape : terminal z j≤body p z j w ∧ body p z j w%2=0 := by
  induction w generalizing j with
  | nil => rw [body]; exact ⟨Nat.le_refl _,(terminal_range z j).2.2⟩
  | cons a u ih =>
    have h := (terminal_range z j).2.1
    have t := (terminal_range z (j+1)).1
    have g := ih (j+1)
    have f := small p j a u.head?
    rw [body,digit]
    omega

theorem endpoint :
    launch p z j (b::w)+skip p j b w=launch p z (j+1) w := by
  have h := small p j b w.head?
  rw [launch,skip,launch,stepUnit,Nat.mul_assoc,←Nat.mul_add,body,digit]
  congr 1;omega

theorem residue :
    (launch p z j w+3)%13=label (armed p j) w.head? := by
  induction w generalizing j with
  | nil => rw [launch,body,terminal_residue]; rfl
  | cons a u ih =>
    have f := congrArg (fun n => (n+3)%13) (endpoint p z j a u)
    dsimp only at f
    rw [ih,skip,Nat.add_right_comm,Nat.add_mod,Nat.mul_mod,alternates,cost] at f
    have g := cancel (odd j) (armed p j) a (armed p (j+1)) u.head?
    rw [Nat.add_mod,Nat.mul_mod,show sign (odd j)%13=sign (odd j) by cases odd j <;> rfl] at g
    have r := low (armed p j) (some a)
    rw [List.head?_cons]
    omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Port
