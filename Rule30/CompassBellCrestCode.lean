import Rule30.CompassBellPort

/-!
A last digit now costs at least 51. Thus a whole nonempty tape
always fits below one return of its last level. The launch date
for a marked singleton reaches that return exactly.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)
open Port.Signal (size grow steps nextWord)

def shade (a b : Bool) :=
  if b then (if a then 0 else 2 : Nat) else 1

def label (a : Bool) : Option Bool → Nat
  | none => 1
  | some b => 13-2*shade a b

def bill (a b c : Bool) : Option Bool → Nat
  | none => 51+2*shade a b
  | some e => 13+2*shade a b+2*shade c e

def rate (p : Target) (j : Nat) (b : Bool) (h : Option Bool) :=
  bill (armed p j) b (armed p (j+1)) h

def body (p : Target) : Nat → Word → Nat
  | _, [] => 0
  | j, b::w => 63-rate p j b w.head? + 64*body p (j+1) w

def date (B : Nat) (p : Target) (j : Nat) (w : Word) :=
  size (B+j)*(body p j w+1)

def pop (B : Nat) (p : Target) (j : Nat) (b : Bool) (w : Word) :=
  size (B+j)*rate p j b w.head?

theorem valid (a b c : Bool) (h : Option Bool) :
    let r := bill a b c h
    13≤r ∧ r≤55 ∧
    (h≠none → r≤21) ∧
    (h=none → 51≤r ∧ (r=51 ↔ a=true ∧ b=true)) ∧
    (64*label c h+(78-r))%26=label a (some b) := by
  cases h with
  | none => decide +revert +kernel
  | some v => decide +revert +kernel

variable (B : Nat) (p : Target) (j : Nat) (b : Bool) (w : Word)

theorem charge (h : Option Bool) :
    let r := rate p j b h
    13≤r ∧ r≤55 ∧
    (h≠none → r≤21) ∧
    (h=none → 51≤r ∧ (r=51 ↔ armed p j=true ∧ b=true)) ∧
    (64*label (armed p (j+1)) h+(78-r))%26=label (armed p j) (some b) :=
  valid ..

theorem advance :
    date B p j (b::w)+pop B p j b w=date B p (j+1) w := by
  have f := charge p j b w.head?
  dsimp only at f
  rw [date,pop,date,←Nat.add_assoc,grow,Nat.mul_assoc,←Nat.mul_add,body]
  congr 1
  omega

theorem span : 13*size (B+j)≤pop B p j b w ∧ pop B p j b w<size (B+(j+1)) := by
  have h := charge p j b w.head?
  dsimp only at h
  rw [pop,←Nat.add_assoc,grow,Nat.mul_comm 13]
  exact ⟨Nat.mul_le_mul_left _ h.1,Nat.mul_lt_mul_of_pos_left (by omega) (Port.Signal.positive _)⟩

theorem hue : (body p j w+1)%26=label (armed p j) w.head? := by
  induction w generalizing j with
  | nil => rfl
  | cons a u ih =>
    have v := charge p j a u.head?
    dsimp only at v
    have h := v.2.2.2.2
    rw [←ih] at h
    rw [body,List.head?_cons]
    omega

theorem odd_digit : (body p j w+1)%2=1 := by
  rw [←Nat.mod_mod_of_dvd _ (show 2∣26 by decide),hue]
  cases w with
  | nil => rfl
  | cons a u => rw [List.head?_cons]; cases armed p j <;> cases a <;> decide

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
