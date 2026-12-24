import Rule30.CouplerStripeSelectBankTogether

/-! Observe 01 and the value written to D one tick later.
A gap between these events has a forced reconstruction using
one bit of state and one tick of lookahead. -/
namespace Rule30.WriteChain.Select.Bank
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Quartet (Source)

def event (x : Row) (j : Int) (t : Nat) : Option Bool :=
  if memory x j t=(false,true) then some (ray x (t+2) (j+4)) else none

def decode (old : Bool) (now later : Option Bool) :=
  match now with
  | some b => b
  | none => if later.isSome then old else !old

variable {x : Row} {j : Int} {s P t : Nat}

theorem read (h : Source x s j P) (l : s≤t) (e : flag x j t) :
    event x j t=some (address x j t) := by
  have a := attempt h l _ _ ⟨rfl,e⟩
  unfold flag at e
  rw [event,if_pos e,(issue a).1.1]

theorem present : (event x j t).isSome=true ↔ flag x j t := by
  unfold event flag
  split <;> simp_all

theorem reconstruct (h : Source x s j P) (l : s≤t) :
    address x j (t+1)=decode (address x j t) (event x j (t+1)) (event x j (t+2)) := by
  by_cases a : flag x j (t+1)
  · rw [read h (by omega) a,decode]
  have e : event x j (t+1)=none := if_neg a
  rw [e,decode]
  split
  · rename_i z
    have g := present.mp z
    have f := (next h (t:=t+1) (by omega)).mp g
    exact f.2.trans (track h l a)
  rename_i z
  exact change h l a (fun g => z (present.mpr g))

theorem restart {y : Row} {k : Int} {a v : Nat}
    (h : Source x s j P) (g : Source y a k P) (l : s≤t) (u : a≤v)
    (f : flag x j t) (e : event x j t=event y k v) :
    address x j t=address y k v := by
  have w : flag y k v := present.mp (e ▸ present.mpr f)
  exact Option.some.inj ((read h l f).symm.trans (e.trans (read g u w)))

end Rule30.WriteChain.Select.Bank
