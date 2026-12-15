import Rule30.CompassBellCode

/-!
One six-bit digit per symbol, followed by a positive odd multiple
of thirteen as the terminal rank. The natural parameter z is an
arbitrary payload carried in that terminal.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell
open Pulse (Word)
open Plan (Target)
open HeadPilot (q live)

def cost (p : Target) (j : Nat) (b : Bool) (h : Option Bool) :=
  delta (odd j) (armed p j) b (armed p (j+1)) h

def digit (p : Target) (j : Nat) (b : Bool) (h : Option Bool) :=
  63-cost p j b h

def terminal (z : Nat) := 12+26*z

def body (p : Target) (z : Nat) : Nat → Word → Nat
  | _, [] => terminal z
  | j, b::w => digit p j b w.head? + 64*body p z (j+1) w

def launch (p : Target) (z j : Nat) (w : Word) :=
  unit j*(body p z j w+1)

def row (p : Target) (z j : Nat) (w : Word) := live (launch p z j w)
def skip (p : Target) (j : Nat) (b : Bool) (w : Word) := unit j*cost p j b w.head?

variable (p : Target) (z j : Nat) (b : Bool) (w : Word)

theorem small (h : Option Bool) :
    1≤cost p j b h ∧ cost p j b h<64 ∧ cost p j b h%2=1 := costs ..

theorem shape : terminal z≤body p z j w ∧ body p z j w%2=0 := by
  induction w generalizing j with
  | nil => rw [body,terminal];omega
  | cons a u ih =>
    have g := ih (j+1)
    have f := small p j a u.head?
    rw [body,digit]
    omega

theorem endpoint :
    launch p z j (b::w)+skip p j b w=launch p z (j+1) w := by
  have h := small p j b w.head?
  rw [launch,skip,launch,stepUnit,Nat.mul_assoc,←Nat.mul_add,body,digit]
  congr 1;omega

theorem range :
    0<skip p j b w ∧ skip p j b w<unit (j+1) := by
  have h := small p j b w.head?
  rw [skip,stepUnit]
  exact ⟨Nat.mul_pos (positive j) h.1,Nat.mul_lt_mul_of_pos_left h.2.1 (positive j)⟩

theorem residue :
    launch p z j w%13=label (armed p j) w.head? := by
  induction w generalizing j with
  | nil =>
    rw [launch,body,terminal,Nat.mul_mod,show (12+26*z+1)%13=0 by omega,
      Nat.mul_zero,List.head?_nil,label]
  | cons a u ih =>
    have f := congrArg (·%13) (endpoint p z j a u)
    dsimp only at f
    rw [ih,skip,Nat.add_mod,Nat.mul_mod,alternates,cost] at f
    have g := cancel (odd j) (armed p j) a (armed p (j+1)) u.head?
    rw [Nat.add_mod,Nat.mul_mod,show sign (odd j)%13=sign (odd j) by cases odd j <;> rfl] at g
    have r := low (armed p j) (some a)
    rw [List.head?_cons]
    omega

theorem advance :
    q.after (row p z j (b::w)) (skip p j b w)=row p z (j+1) w := by
  rw [row,Ring.advance,endpoint,row]

end Rule30.Rotor.Front.Pair.Compass.Bell
