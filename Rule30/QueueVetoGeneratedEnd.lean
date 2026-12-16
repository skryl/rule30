import Rule30.QueueVetoGeneratedCode

/-! A tape with no remaining ones can only drain. This predicate
first holds exactly at the first wholly generated tape on the
terminating input. It never holds on the productive input. -/
namespace Rule30.QueueVeto.Generated
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)

variable (k : Nat) (b : Bool)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

variable (n : Nat)

def draining (s : CTS.Config program) := true ∉ s.tape

private theorem residual (w : Word) (i : Nat) (l : i≤w.length) :
    ∃ z, (state program w i).tape=w.drop i++z := by
  induction i with
  | zero => exact ⟨[],by rw [List.drop_zero,List.append_nil];rfl⟩
  | succ i ih =>
    obtain ⟨z,e⟩ := ih (by omega)
    rw [successor]
    rw [←List.getElem_cons_drop_succ_eq_drop (by omega : i<w.length)] at e
    cases j : state program w i with
    | mk q v =>
      rw [j] at e
      change v=_ at e
      rw [e,CTS.next]
      cases w[i]
      · exact ⟨z,rfl⟩
      exact ⟨z++program.rules q,by simp [List.append_assoc]⟩

theorem retained (i : Nat) (l : i<count n) : ¬draining (current b n i) := by
  have a := length b n
  obtain ⟨z,h⟩ := residual (input b n) i (by omega)
  change ¬true ∉ (state program (input b n) i).tape
  have e : input b n=(b::true::zeros n)++[true] := rfl
  have k : i≤(b::true::zeros n).length := by
    rw [e,List.length_append,show [true].length=1 from rfl] at a
    omega
  rw [h]
  intro q
  apply q
  rw [e,List.drop_append_of_le_length k]
  simp

private theorem empties (s : CTS.Config program) (q : draining s) :
    CTS.halted (iterateSource CTS.next s s.tape.length) := by
  cases s with
  | mk p w =>
    induction w generalizing p with
    | nil => rfl
    | cons v w ih =>
      change true ∉ v::w at q
      cases v with
      | true => exact False.elim (q (by simp))
      | false =>
        apply ih
        exact fun h => q (List.mem_cons_of_mem _ h)

theorem safe (i : Nat) : ¬draining (current true n i) := by
  intro h
  apply productive n (i+(current true n i).tape.length)
  rw [current,state,plus]
  exact empties _ h

theorem reached : draining (current false n (count n)) := by
  rw [generated]
  change true ∉ zeros 100
  exact (show ∀ m, true ∉ zeros m by intro m;simp [zeros]) _

theorem agrees : Halts CTS.next draining (first (input b n)) ↔
    Halts CTS.next CTS.halted (first (input b n)) := by
  rw [halting]
  cases b
  · exact iff_of_true ⟨_,reached n⟩ rfl
  exact iff_of_false (fun ⟨i,h⟩ => safe n i h) (by decide)

end Rule30.QueueVeto.Generated
