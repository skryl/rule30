import Rule30.CompassRingSignal

/-!
Three adjacent sites distinguish all six nonempty cases and the
empty case. Separate single-cell lines select the appendants.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open Pulse (Word)

def decode (x : Row) : Option (Nat × Bool) :=
  match x 70,x 71,x 72 with
  | true,false,true => some (0,false)
  | false,true,false => some (0,true)
  | false,true,true => some (1,false)
  | true,false,false => some (1,true)
  | true,true,true => some (2,false)
  | true,true,false => some (2,true)
  | _,_,_ => none

theorem triple (j : Nat) (w : Word) :
    decode (row j w)=w.head?.map (fun b => (j%3,b)) := by
  rw [decode,arrival _ _ _ (by decide),arrival _ _ _ (by decide),arrival _ _ _ (by decide),label]
  have : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  generalize w.head?=v
  cases v with
  | none => rcases this with h|h|h <;> rw [h] <;> decide
  | some b => rcases this with h|h|h <;> rw [h] <;> cases b <;> decide

def line (i : Nat) : Int := if i=0 then 69 else if i=1 then 85 else 119

theorem arm (j : Nat) (w : Word) {i : Nat} (h : i<3) :
    row j w (line i)=decide (j%3=i ∧ w.head?=some true) := by
  obtain ⟨a,b,c⟩ := fires j w
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with e|e|e <;> rw [e]
  · exact a
  · exact b
  exact c

def output (r : Nat → Word) (x : Row) :=
  if x 69 then r 0 else if x 85 then r 1 else if x 119 then r 2 else []

theorem selected (j : Nat) (b : Bool) (w : Word) (r : Nat → Word) :
    output r (row j (b::w))=if b then r (j%3) else [] := by
  obtain ⟨a,c,d⟩ := fires j (b::w)
  rw [output,a,c,d,List.head?_cons]
  have : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases this with e|e|e <;> cases b <;> simp [e]

end Rule30.Rotor.Front.Pair.Compass.Ring
