import Rule30.CompassBellCrestPhoto

/-!
For an append with a surviving prefix, the extra time is a whole
number of returns to the snapshot at clearance. This number depends
only on the appendant and the end phase. If nothing survived, count
clearances at the new head instead. Both counts have a table bound.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Port.Signal (size grow)

def turns (p : Target) (k : Nat) (v : Word) :=
  match v.head? with
  | none => 0
  | some b => (64*body p k v+38-2*shade (armed p k) b)/13

variable (B : Nat) (p : Target) (j : Nat) (b : Bool) (u v : Word)

theorem shade_le (a b : Bool) : shade a b≤2 := by
  cases a <;> cases b <;> decide

theorem revise :
    body p j [b]+13*turns p (j+1) v=body p j (b::v) := by
  cases v with
  | nil => simp [turns]
  | cons c v =>
    have h := hue p (j+1) (c::v)
    rw [List.head?_cons,label] at h
    have e := shade_le (armed p j) b
    have g := shade_le (armed p (j+1)) c
    rw [turns,List.head?_cons,body,body.eq_2 p j b (c::v),body.eq_1]
    simp only [rate,bill,List.head?_nil,List.head?_cons]
    omega

theorem appendTurns :
    date B p j (b::u)+due (B+j+u.length)*turns p (j+u.length+1) v=
      date B p j (b::(u++v)) := by
  induction u generalizing j b with
  | nil =>
    rw [List.length_nil,Nat.add_zero,Nat.add_zero,List.nil_append,date,date,due,
      Nat.mul_comm 13,Nat.mul_assoc,←Nat.mul_add,←revise p j b v]
    congr 1; omega
  | cons c w ih =>
    have g := ih (j+1) c
    have f := advance B p j b (c::w)
    have h := advance B p j b (c::(w++v))
    rw [show pop B p j b (c::(w++v))=pop B p j b (c::w) from rfl] at h
    rw [List.length_cons,show B+j+(w.length+1)=B+(j+1)+w.length by omega,
      show j+(w.length+1)+1=j+1+w.length+1 by omega,List.cons_append]
    omega

theorem appendFresh :
    date B p j []+size (B+j)*body p j v=date B p j v := by
  rw [date,date,body,←Nat.mul_add,Nat.add_comm 1]

theorem boundedBody : body p j v<64^v.length := by
  induction v generalizing j with
  | nil => simp [body]
  | cons c w ih =>
    have h := ih (j+1)
    rw [body,List.length_cons,Nat.pow_succ]
    omega

theorem boundedTurns : turns p j v<64^(v.length+1) := by
  have h := boundedBody p j v
  rw [turns,Nat.pow_succ]
  split <;> omega

theorem countLimit (a : Bool) (k : Nat) :
    let w := emit p j a
    body p k w<64^(p.width+1) ∧ turns p k w<64^(p.width+1) := by
  dsimp only
  have h := bounded p j a
  exact ⟨Nat.lt_of_lt_of_le (boundedBody ..) (Nat.pow_le_pow_right (by decide) (by omega)),
    Nat.lt_of_lt_of_le (boundedTurns ..) (Nat.pow_le_pow_right (by decide) (by omega))⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
