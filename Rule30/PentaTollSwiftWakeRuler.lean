import Rule30.PentaTollSwiftWakeStreamReturn

/-!
A finite seed can have as many independent pairs of operands and
target bits as desired. In each twelve-cell packet, a generated sum
bit and the complement of the OR feed the next raw Rule 30 update.
The result is a controlled toggle of the target bit. The gates work
in parallel. No carry, sum or response table goes in the seed.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
open Ruler
set_option Elab.async false
set_option maxHeartbeats 1600000

structure Inputs where
  a : Bool
  b : Bool
  c : Bool
deriving Repr, DecidableEq

def Inputs.sum (p : Inputs) := p.a ^^ p.b
def Inputs.out (p : Inputs) := p.c ^^ (p.a && p.b)

abbrev Tape := Int → Option Inputs

def data (w : List Inputs) : Tape := fun i =>
  if i<0 then none else w[i.toNat]?

def bits : Option Inputs → Int → Bool
  | none, _ => false
  | some p, r =>
    if r=0 ∨ r=10 then true
    else if r=8 then p.b else if r=9 then p.a else if r=11 then p.c
    else false

def seed (w : Tape) : Row := fun i => bits (w ((-i)/12)) ((-i)%12)

def address (i : Int) := 12*i+11
def slot (x : Row) (t : Nat) (k : Int) := frame x t (-k)

variable {w : Tape} {p : Inputs} {i r : Int}

theorem packet (w : Tape) (i r : Int) (l : 0≤r) (u : r<12) :
    seed w (-(12*i+r))=bits (w i) r := by
  rw [seed,Int.neg_neg,show (12*i+r)/12=i by omega,
    show (12*i+r)%12=r by omega]

theorem bound (w : List Inputs) (i : Int) (h : i≤ -12*↑w.length ∨ 0<i) :
    seed (data w) i=false := by
  unfold seed data
  split
  · rfl
  rw [List.getElem?_eq_none (by omega)]
  rfl

theorem clear (w : List Inputs) : Clear (seed (data w)) 0 :=
  fun i h => bound w i (Or.inr h)

theorem first (x : Row) (k : Int) :
    slot x 1 k=(x (-k) ^^ (x (-(k-1)) || x (-(k-2)))) := by
  rw [slot,frame,Int.natCast_one,Stream.sent,show -k+1= -(k-1) by omega,
    show -k+2= -(k-2) by omega]

theorem second (x : Row) (k : Int) :
    slot x 2 k=(slot x 1 k ^^ (slot x 1 (k-1) || slot x 1 (k-2))) := by
  rw [slot,show 2=1+1 by rfl,tick,control,show -k+1= -(k-1) by omega,
    show -k+2= -(k-2) by omega]
  rfl

theorem five (x : Row) (k : Int) :
    slot x 2 k=(x (-k) ^^ (!(x (-(k-1)) ^^ x (-(k-2))) &&
      (x (-(k-3)) || x (-(k-4))))) := by
  rw [slot,frame,show ((2:Nat):Int)=2 by decide,Stream.two,Int.add_sub_cancel,
    show -k+2-1= -(k-1) by omega,show -k+2= -(k-2) by omega,
    show -(k-2)+1= -(k-3) by omega,show -(k-2)+2= -(k-4) by omega]

theorem generated (h : w i=some p) :
    slot (seed w) 1 (address i-2)=p.sum ∧
    slot (seed w) 1 (address i-1)= !(p.a || p.b) ∧
    slot (seed w) 1 (address i)= !p.c := by
  simp only [first,address,show ∀ j : Int, 12*j+11-2=12*j+9 by omega,
    show ∀ j : Int, 12*j+11-1=12*j+10 by omega,
    show ∀ j : Int, 12*j+9-1=12*j+8 by omega,
    show ∀ j : Int, 12*j+9-2=12*j+7 by omega,
    show ∀ j : Int, 12*j+10-1=12*j+9 by omega,
    show ∀ j : Int, 12*j+10-2=12*j+8 by omega,
    packet w i 7 (by decide) (by decide),packet w i 8 (by decide) (by decide),
    packet w i 9 (by decide) (by decide),packet w i 10 (by decide) (by decide),
    packet w i 11 (by decide) (by decide),h]
  simp [bits,Inputs.sum]

theorem controlled (h : w i=some p) :
    slot (seed w) 2 (address i)=p.out := by
  obtain ⟨s,g,c⟩ := generated h
  rw [second,s,g,c,Inputs.sum,Inputs.out]
  cases p.a <;> cases p.b <;> cases p.c <;> decide

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
