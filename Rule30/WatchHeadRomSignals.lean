import Rule30.WatchHeadRomWord

/-!
At a launch, sites 12, 14 and 202 indicate empty, zero and one.
Each program site performs the selected hold or flip. The same
facts apply to every word length and to every program width.
-/
namespace Rule30.HeadRom
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)

theorem wires (d : Deck) (j : Nat) (w : Word) :
    signals (row d j w)=(w.isEmpty,decide (w.head?=some false),decide (w.head?=some true)) := by
  rw [row,visible,residue,label]
  have : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  cases w with
  | nil => rcases this with h|h|h|h <;> rw [h] <;> decide +kernel
  | cons b w =>
    rw [List.isEmpty_cons,List.head?_cons]
    rcases this with h|h|h|h <;> rw [h] <;> cases b <;> decide +kernel

theorem empty (d : Deck) (j : Nat) (w : Word) : row d j w 12=w.isEmpty :=
  congrArg Prod.fst (wires d j w)

theorem head (d : Deck) (j : Nat) (b : Bool) (w : Word) :
    row d j (b::w) 202=b := by
  have h := congrArg (fun a => a.2.2) (wires d j (b::w))
  simpa [signals] using h

theorem issue (c : Fin 16) (j : Nat) (h : Option Bool) :
    result c (label j h)=if h=some true then c.val.testBit (j%4) else false := by
  obtain ⟨a,b,e⟩ := inactive c
  have v : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  by_cases z : h=some true
  · rw [if_pos z,z]
    exact selected c ⟨j%4,by omega⟩
  have p : label j h=0 ∨ label j h=5 ∨ label j h=10 := by
    rw [label]
    cases h with
    | none => rcases v with g|g|g|g <;> rw [g] <;> decide
    | some u =>
      cases u
      · rcases v with g|g|g|g <;> rw [g] <;> decide
      exact False.elim (z rfl)
  rw [if_neg z]
  rcases p with g|g|g
  · rw [g,a]
  · rw [g,b]
  rw [g,e]

def answer (d : Deck) (j : Nat) (w : Word) (i : Nat) :=
  if w.head?=some true then (d.get i).val.testBit (j%4) else false

theorem parallel (d : Deck) (j : Nat) (w : Word) (i : Nat) (a : i<d.length) :
    read (row d j w) i=answer d j w i := by
  rw [row,reading _ _ _ a,residue,issue,answer]

theorem gates (d : Deck) (j : Nat) (w : Word) (i : Nat) (a : i<d.length) :
    let x := row d j w
    frame x 1 (mark i)=if answer d j w i then x (mark i) else !x (mark i) := by
  dsimp only
  rw [action,parallel d j w i a]

end Rule30.HeadRom
