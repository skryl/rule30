import Rule30.TransitBracketExpand

/-!
The fourfold expansion preserves exactly the designated-one
language under a simple block code. All source commands,
including the terminal empty configuration, are covered.
-/
namespace Rule30.Transit.Bracket.Four
open Rotor.Front.Pair.Compass
open _root_.Rule30.Plan (Target)
open Pulse (Word)
open Queue.Filter (Mark)
open CTS (Config next initial)

theorem block (p : Target) (c : Config p.prog) :
    iterateSource next (embed p c) 4=embed p (next c) ∧
      ∀ i<4, (expand p).marked (iterateSource next (embed p c) i) ↔ i=2 ∧ p.marked c := by
  cases c with
  | mk q w =>
    cases w with
    | nil =>
      refine ⟨rfl,?_⟩
      intro i h
      have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases a with rfl|rfl|rfl|rfl <;>
        simp [iterateSource,embed,place,pack,next,Target.marked]
    | cons b w =>
      obtain ⟨e,g,u,r⟩ := steps p q b w
      refine ⟨r,?_⟩
      intro i h
      have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases a with rfl|rfl|rfl|rfl
      · rw [iterateSource,embed,atSlot]
        simp
      · change (expand p).marked (next _) ↔ _
        rw [e,atSlot]
        simp
      · change (expand p).marked (next (next _)) ↔ _
        rw [g,atSlot]
        simp [Target.marked]
      change (expand p).marked (next (next (next _))) ↔ _
      rw [u,atSlot]
      simp

theorem observe (p : Target) (c : Config p.prog) (n : Nat) :
    (expand p).marked (iterateSource next (embed p c) n) ↔
      n%4=2 ∧ p.marked (iterateSource next c (n/4)) := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    by_cases h : n<4
    · rw [Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,iterateSource, (block p c).2 n h]
    have g := ih (n-4) (by omega) (next c)
    have e : iterateSource next (embed p c) n=
        iterateSource next (embed p (next c)) (n-4) := by
      rw [←(block p c).1]
      have b : n=n-4+4 := by omega
      conv => lhs;rw [b]
      rfl
    rw [e,g,show (n-4)%4=n%4 by omega,
      show n/4=(n-4)/4+1 by omega,iterateSource next c]

theorem preserves (p : Target) (w : Word) :
    Mark (expand p) (pack w) ↔ Mark p w := by
  have e : initial (expand p).prog (pack w)=embed p (initial p.prog w) := rfl
  rw [Mark,Mark,e]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n/4,((observe p _ n).mp h).2⟩
  rintro ⟨n,h⟩
  refine ⟨4*n+2, (observe p _ _).mpr ⟨by omega,?_⟩⟩
  rwa [show (4*n+2)/4=n by omega]

end Rule30.Transit.Bracket.Four