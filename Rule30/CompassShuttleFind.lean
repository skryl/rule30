import Rule30.CompassShuttleCursor

/-!
The lower scan uses only the empty signal and first-clearance pops.
Neither the old last bit nor any earlier symbol is an output.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Shuttle
open Pulse (Word)
open HeadPilot (q live)
open Ring (Pop body scale launch row)

inductive Find : Row → Nat → Nat → Prop
  | stop {x j t} : Pop x j t → q.after x t 2=true → Find x j t
  | more {x j t k u} : Pop x j t → Find (q.after x t) k u → Find x k (t+u)

theorem found {x : Row} {j t : Nat} :
    Find x j t ↔ ∃ b, Ring.Search x j b t := by
  constructor
  · intro h
    induction h with
    | stop p g => exact ⟨_,.stop p g⟩
    | more p _ ih =>
      obtain ⟨_,g⟩ := ih
      exact ⟨_,.more p g⟩
  rintro ⟨_,g⟩
  induction g with
  | stop p u => exact .stop p u
  | more p _ ih => exact .more p ih

theorem unique {x : Row} {j k t u : Nat} (a : Find x j t) (b : Find x k u) :
    j=k ∧ t=u := by
  obtain ⟨_,g⟩ := found.mp a
  obtain ⟨_,h⟩ := found.mp b
  obtain ⟨i,_,v⟩ := Ring.determined g h
  exact ⟨i,v⟩

theorem through (j : Nat) (u : Word) (b : Bool) :
    let k := j+u.length
    ∃ t, Find (row j (u++[b])) k t ∧
      q.after (row j (u++[b])) t=live (scale k*208) ∧ t<scale k*6 := by
  obtain ⟨t,g,e⟩ := Ring.search j u b
  obtain ⟨d,h,_,p⟩ := Ring.split j u b
  dsimp only
  refine ⟨t,found.mpr ⟨b,g⟩,?_,?_⟩
  · rw [row,Ring.advance,e]
  have := Ring.positive j
  rw [p [],Ring.weight] at e
  cases b <;> simp [Bool.toNat] at e <;> omega

end Rule30.Rotor.Front.Pair.Compass.Shuttle
