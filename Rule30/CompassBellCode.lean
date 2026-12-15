import Rule30.CompassSpanOutput

/-!
A version of the thirteen-phase Ring for an arbitrary marked
cyclic program. Only a Boolean test for the designated phase is
sent to the gate. The phase itself need not fit in thirteen states.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell
open Pulse (Word)
open Plan (Target)
open HeadPilot (q live)

def phase (p : Target) (j : Nat) : Fin p.prog.size :=
  ⟨j%p.prog.size,Nat.mod_lt _ p.prog.positive⟩

def armed (p : Target) (j : Nat) := decide (phase p j=p.mark)

def odd (j : Nat) := decide (j%2=1)

def label (a : Bool) : Option Bool → Nat
  | none => 0
  | some false => if a then 4 else 10
  | some true => if a then 3 else 1

def base (a b : Bool) : Nat :=
  if a then (if b then 23 else 9) else (if b then 25 else 3)

def charge (o a b : Bool) :=
  if o then 26-base a b else base a b

def preview (o a : Bool) : Option Bool → Nat
  | none => 0
  | some b => charge o a b+13

def delta (o a b c : Bool) (h : Option Bool) :=
  charge o a b+preview (!o) c h

theorem costs (o a b c : Bool) (h : Option Bool) :
    1≤delta o a b c h ∧ delta o a b c h<64 ∧ delta o a b c h%2=1 := by
  cases h with
  | none => decide +revert +kernel
  | some u => decide +revert +kernel

def sign (o : Bool) := if o then 12 else 1

theorem cancel (o a b c : Bool) (h : Option Bool) :
    (label a (some b)+sign o*delta o a b c h)%13=label c h := by
  cases h with
  | none => decide +revert +kernel
  | some u => decide +revert +kernel

theorem low (a : Bool) (h : Option Bool) : label a h<13 := by
  cases h with
  | none => decide +revert
  | some u => decide +revert

def unit (j : Nat) := 2^(6*j)
theorem positive (j : Nat) : 0<unit j := Nat.two_pow_pos _

theorem stepUnit (j : Nat) : unit (j+1)=unit j*64 := by
  rw [unit,unit,Nat.mul_succ,Nat.pow_add]

theorem reverse (j : Nat) : odd (j+1)=(!odd j) := by
  rw [Bool.eq_iff_iff,odd,odd,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem alternates (j : Nat) : unit j%13=sign (odd j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [stepUnit,Nat.mul_mod,ih,reverse]
    cases odd j <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Bell
