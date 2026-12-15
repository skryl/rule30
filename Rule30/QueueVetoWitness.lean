import Rule30.QueueVetoPass

/-!
The generated phase-four read differs only at its head. A silent
read reaches a loop which continues to write one fresh 00100 every
five commands. The other branch reads its first marked one here.
-/
namespace Rule30.QueueVeto
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (initial next Config)
open Siren (after)
open Plan (Target)

def trial (r s : Nat) := size r s+4
def atHead (b : Bool) : State := ⟨p.mark,b::live⟩
def start (r s : Nat) (b : Bool) := Start (tape r s b)

theorem few (b : Bool) : Walk (Start (batch b)) 4 (atHead b) := by
  constructor
  · cases b <;> rfl
  intro i h
  have f : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases f with rfl|rfl|rfl|rfl
  · intro g;exact (by decide : (0:Nat)≠4) (congrArg Fin.val g.1)
  · intro g;exact (by decide : (1:Nat)≠4) (congrArg Fin.val g.1)
  · intro g;exact (by decide : (2:Nat)≠4) (congrArg Fin.val g.1)
  intro g;exact (by decide : (3:Nat)≠4) (congrArg Fin.val g.1)

theorem prior (r s : Nat) (b : Bool) :
    Walk (start r s b) (trial r s) (atHead b) :=
  (passes r s b).join (few b)

theorem marked (r s : Nat) : Siren.First p (start r s true) (trial r s) := by
  refine ⟨?_,(prior r s true).earlier⟩
  rw [(prior r s true).done]
  exact ⟨rfl,rfl⟩

theorem missed : Walk (atHead false) 1 (Start live) := by
  refine ⟨rfl,?_⟩
  intro i h
  obtain rfl : i=0 := by omega
  intro f
  exact Bool.false_ne_true (Option.some.inj f.2)

theorem laps (n : Nat) : Walk (Start live) (5*n) (Start live) := by
  induction n with
  | zero => exact ⟨rfl,by intro i h;omega⟩
  | succ n ih =>
    have loop : Walk (Start live) 5 (Start live) :=
      (show Pass live live from block false false true).end
    rw [Nat.mul_succ]
    exact ih.join loop

def turns (r s n : Nat) := trial r s+1+5*n

theorem repeats (r s n : Nat) :
    Walk (start r s false) (turns r s n) (Start live) :=
  ((prior r s false).join missed).join (laps n)

theorem silent (r s : Nat) : ¬ Halts next p.marked (start r s false) := by
  rintro ⟨n,h⟩
  exact (repeats r s n).earlier n (by unfold turns;omega) h

theorem productive (r s n : Nat) :
    (after (start r s false) n).tape≠[] ∧
    (after (start r s false) (turns r s n+2)).phase.val=2 ∧
    (after (start r s false) (turns r s n+2)).tape.head?=some true := by
  rw [Siren.add _ (turns ..),(repeats r s n).done]
  refine ⟨?_,rfl,rfl⟩
  intro h
  have f := (repeats r s n).done
  rw [show turns r s n=n+(turns r s n-n) by unfold turns;omega,
    Siren.add,Siren.freeze h] at f
  rw [f] at h
  contradiction

end Rule30.QueueVeto
