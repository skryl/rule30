import Rule30.CompassSwingAlarm

/-!
A second test ignores the count and the appendant names.
Two consecutive positive input symbols suffice. The invariant
that a nonempty compiled word ends in zero rules out a false
pair straddling a singleton and its own appendant.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Swing
open Pulse (Word)
open Plan (Target)
open Siren (target after)
open CTS (Config next)

def Ended (w : Word) := w=[] ∨ ∃ v : Word, w=v++[false]

variable {p : Target} {c : Config (target p).prog} {w v : Word}

theorem Ended.append (a : Ended w) (b : Ended v) : Ended (w++v) := by
  rcases b with rfl|⟨u,rfl⟩
  · simpa
  exact Or.inr ⟨w++u,by simp⟩

theorem Ended.tail {b : Bool} (h : Ended (b::w)) : Ended w := by
  rcases h with z|⟨u,e⟩
  · contradiction
  cases u with
  | nil => exact Or.inl (List.cons.inj e).2
  | cons a u => exact Or.inr ⟨u,(List.cons.inj e).2⟩

theorem blockEnd (w : Word) : Ended (Siren.encode w) := by
  induction w with
  | nil => exact Or.inl rfl
  | cons b w ih =>
    exact Ended.append (w:=[b,false,false,false])
      (Or.inr ⟨[b,false,false],rfl⟩) ih

theorem Ended.advance (h : Ended c.tape) : Ended (next c).tape := by
  cases c with
  | mk i v =>
    cases v with
    | nil => exact h
    | cons b v =>
      change Ended (b::v) at h
      cases b with
      | false => exact h.tail
      | true =>
        apply h.tail.append
        have z : (target p).prog.rules i=Siren.flag ∨
            ∃ u, (target p).prog.rules i=Siren.encode u := Siren.outputs p i true
        rcases z with z|⟨u,z⟩
        · rw [z];exact Or.inr ⟨[false,true,true],rfl⟩
        rw [z];exact blockEnd _

theorem finalBit (p : Target) (w : Word) (m : Nat) :
    Ended (after (Siren.start p w) m).tape := by
  induction m with
  | zero => exact blockEnd w
  | succ m ih => rw [Siren.add];exact ih.advance (p:=p)

theorem adjacent (h : Ended c.tape) :
    (c.tape.head?=some true ∧ (next c).tape.head?=some true) ↔
      ∃ v, c.tape=true::true::v := by
  cases c with
  | mk i w =>
    cases w with
    | nil => simp
    | cons b v =>
      cases b with
      | false => simp
      | true =>
        cases v with
        | nil =>
          change Ended [true] at h
          rcases h with h|⟨u,e⟩
          · contradiction
          have a := congrArg List.length e
          simp at a
          rw [a] at e
          contradiction
        | cons b u => simp [next]

end Rule30.Rotor.Front.Pair.Compass.Swing
