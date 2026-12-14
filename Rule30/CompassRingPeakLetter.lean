import Rule30.CompassRingPeakRound

/-!
A fixed two-record lookup. An outer none suppresses a record,
an inner none denotes end of input. Even an infinite continuation
after an empty input cannot generate a second end marker.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Peak
open HeadPilot (q live)
open Pulse (Word)

def parse (a : Nat) : Option (Option Bool) :=
  if a=0 then some none else
  if a=8 ∨ a=11 ∨ a=7 then some (some false) else
  if a=10 ∨ a=4 ∨ a=12 then some (some true) else none

instance usableDec (d : Nat) : Decidable (usable d) := by unfold usable;infer_instance

def emit (x : Row) (t u : Nat) : Option (Option Bool) :=
  if usable (jump x t u) then parse (hue x t) else none

theorem table (j : Nat) (b : Option Bool) : parse (label j b)=some b := by
  have a : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rw [label]
  cases b with
  | none => rcases a with h|h|h <;> rw [h] <;> decide
  | some b => rcases a with h|h|h <;> rw [h] <;> cases b <;> decide

theorem silent (j : Nat) : parse (scale j%13)=none := by
  have a : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rw [rotating]
  rcases a with h|h|h <;> rw [h] <;> decide

theorem seen (w : Word) (j : Nat) :
    hue (code.row w) (whenAt w j)=
      if j≤w.length then label j (w.drop j).head? else scale j%13 := by
  rw [encoded,row,color,atTime,address]
  split
  · exact residue ..
  rfl

theorem palette {w : Word} {j : Nat} (a : j≤w.length) :
    (hue (code.row w) (whenAt w j),hue (code.row w) (announce w j))=
      (label j (w.drop j).head?,(label j (w.drop j).head?+scale (j%3))%13) := by
  have e := seen w j
  rw [if_pos a] at e
  rw [e]
  rw [encoded,row,color] at e
  rw [encoded,row,color,announce,←Nat.add_assoc,Nat.add_mod,rotating,e,Nat.add_mod_mod]

theorem letter (w : Word) (j : Nat) :
    emit (code.row w) (whenAt w j) (announce w j)=
      if j≤w.length then some (w.drop j).head? else none := by
  have a := ((chosen w _ _).mpr ⟨j,rfl,rfl⟩).2
  rw [emit,if_pos a,seen]
  split
  · exact table ..
  exact silent _

theorem content {w : Word} {t u : Nat} {b : Option Bool}
    (a : Link (code.row w) t u) :
    emit (code.row w) t u=some b ↔
    ∃ j, j≤w.length ∧ t=whenAt w j ∧ u=announce w j ∧ (w.drop j).head?=b := by
  constructor
  · intro h
    have z : usable (jump (code.row w) t u) := by
      apply Classical.byContradiction
      intro v
      rw [emit,if_neg v] at h
      contradiction
    obtain ⟨j,rfl,rfl⟩ := (chosen w _ _).mp ⟨a,z⟩
    rw [letter] at h
    split at h
    · next g => exact ⟨j,g,rfl,rfl,Option.some.inj h⟩
    contradiction
  rintro ⟨j,g,rfl,rfl,rfl⟩
  rw [letter,if_pos g]

theorem terminal {w : Word} {t u : Nat} :
    Link (code.row w) t u ∧ emit (code.row w) t u=some none ↔
    t=whenAt w w.length ∧ u=announce w w.length := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨j,g,rfl,rfl,b⟩ := (content a).mp h
    rw [List.head?_eq_none_iff,List.drop_eq_nil_iff] at b
    rw [Nat.le_antisymm g b]
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨pair ..,by simp [letter]⟩

theorem delay (w : Word) :
    announce w w.length=14*scale w.length-launch 0 w := by
  have h := atTime w w.length
  rw [address,if_pos (Nat.le_refl _),List.drop_length,tip] at h
  rw [announce]
  omega

end Rule30.Rotor.Front.Pair.Compass.Ring.Peak
