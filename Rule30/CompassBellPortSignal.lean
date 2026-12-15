import Rule30.CompassBellPortTap

/-!
The quotient at a nonempty launch has one of four residues modulo
26. Put the marked case at 13 and the three other cases at 15,
17 and 19. A pop advances within this same half cycle. The empty
quotient 2 also keeps each append below the first contact at the
new end.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
open Pulse (Word)
open Plan (Target)
open Ruler (frame)

def kind (a b : Bool) :=
  if b then (if a then 0 else 2 : Nat) else if a then 3 else 1

def code (a : Bool) : Option Bool → Nat
  | none => 2
  | some b => 13+2*kind a b

def bill (a b c : Bool) : Option Bool → Nat
  | none => 11-2*kind a b
  | some v => 13-2*kind a b-2*kind c v

def rate (p : Target) (j : Nat) (b : Bool) (h : Option Bool) :=
  bill (armed p j) b (armed p (j+1)) h

def body (p : Target) : Nat → Word → Nat
  | _, [] => 1
  | j, b::w => 63-rate p j b w.head? + 64*body p (j+1) w

def index (p : Target) (j : Nat) (w : Word) := unit j*(body p j w+1)
def size (j : Nat) := 32*unit j
def date (p : Target) (j : Nat) (w : Word) := 32*index p j w
def pop (p : Target) (j : Nat) (b : Bool) (w : Word) := size j*rate p j b w.head?

theorem valid (a b c : Bool) (h : Option Bool) :
    let r := bill a b c h
    1≤r ∧ r≤13 ∧
    13≤code a (some b) ∧ code a (some b)+r≤26 ∧
    (code a (some b)=13 ↔ a=true ∧ b=true) ∧
    (64*code c h+(26-r))%26=code a (some b) := by
  cases h with
  | none => decide +revert +kernel
  | some v => decide +revert +kernel

theorem positive (j : Nat) : 0<size j := Nat.mul_pos (by decide) (Bell.positive _)

theorem grow (j : Nat) : size (j+1)=size j*64 := by
  rw [size,size,stepUnit,Nat.mul_assoc]

variable (p : Target) (j : Nat) (b : Bool) (w : Word)

theorem charge (h : Option Bool) :
    let r := rate p j b h
    1≤r ∧ r≤13 ∧
    13≤code (armed p j) (some b) ∧ code (armed p j) (some b)+r≤26 ∧
    (code (armed p j) (some b)=13 ↔ armed p j=true ∧ b=true) ∧
    (64*code (armed p (j+1)) h+(26-r))%26=code (armed p j) (some b) :=
  valid ..

theorem timed : date p j w=size j*(body p j w+1) := by
  rw [date,index,size,Nat.mul_assoc]

theorem clear :
    index p j (b::w)+unit j*rate p j b w.head?=index p (j+1) w := by
  have f := charge p j b w.head?
  dsimp only at f
  rw [index,index,stepUnit,Nat.mul_assoc,←Nat.mul_add,body]
  congr 1
  omega

theorem advance :
    date p j (b::w)+pop p j b w=date p (j+1) w := by
  rw [date,pop,size,Nat.mul_assoc,←Nat.mul_add,clear,date]

theorem span : 0<pop p j b w ∧ pop p j b w<size (j+1) := by
  have h := charge p j b w.head?
  dsimp only at h
  rw [pop,grow]
  exact ⟨Nat.mul_pos (positive _) h.1,Nat.mul_lt_mul_of_pos_left (by omega) (positive _)⟩

theorem hue :
    (body p j w+1)%26=code (armed p j) w.head? := by
  induction w generalizing j with
  | nil => rfl
  | cons a u ih =>
    have v := charge p j a u.head?
    dsimp only at v
    specialize ih (j+1)
    have h := v.2.2.2.2.2
    rw [←ih] at h
    rw [body,List.head?_cons]
    omega

theorem odd_digit : (body p j (b::w)+1)%2=1 := by
  rw [←Nat.mod_mod_of_dvd _ (show 2∣26 by decide),hue,List.head?_cons,code]
  omega

theorem large :
    code (armed p j) (some b)=13 ↔ Bridge.marked p j (b::w) := by
  rw [(charge p j b w.head?).2.2.2.2.1,Bridge.marked,armed,decide_eq_true_eq]
  simp

end Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
