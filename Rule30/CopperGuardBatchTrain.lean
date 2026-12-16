import Rule30.CopperGuardBatchStep

/-!
The live pair. Exactly the same generated words are read at
different phases. The first execution starts emitting flags.
The second retains and regenerates the ordinary queue forever.
-/
namespace Rule30.Copper.GuardBatch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open Siren (packet plain)

theorem shift (s n j : Nat) (b : Bool) (u v : Nat) :
    current s n j b (u+v)=Siren.after (current s n j b u) v :=
  Siren.add _ _ _

theorem plainJoin (u v : Word) : plain (u++v) = plain u++plain v := List.map_append

theorem load (s n j : Nat) (b : Bool) :
    current s n j b (4*span s j)=packet tag (span s j)
      (plain (if b then tail s n j else [])++trainOut j) := by
  change Siren.after (Siren.start tag (source s n j b)) _=_
  rw [Siren.source,source,stem,plainJoin,plainJoin,plainJoin]
  simp only [List.append_assoc]
  rw [show 4*span s j=4*(3*j)+(12*writes j+4*pad s j) by unfold span;omega,
    Siren.add _ (4*(3*j)),skip,Nat.zero_add,Siren.add _ (12*writes j),
    generate _ _ (by omega),List.append_assoc,skip]
  rfl

theorem firstBatch (s n j : Nat) :
    current s n j false (4*head s j)=packet tag (head s j) (Siren.train (writes j)) := by
  rw [show 4*head s j=4*span s j+12*writes j by unfold head;omega,shift,load]
  have e := mark (span s j) (writes j) (by unfold span pad;omega) []
  rw [List.append_nil,List.nil_append] at e
  exact e

theorem train (s n j k : Nat) :
    current s n j false (4*(head s j+k)) =
      packet tag (head s j+k) (Siren.train (writes j+k)) := by
  induction k with
  | zero => exact firstBatch s n j
  | succ k ih =>
    rw [←Nat.add_assoc,Nat.mul_succ,shift,ih]
    have p : 0<writes j+k := by unfold writes; omega
    rw [←Nat.add_assoc (writes j) k 1]
    generalize writes j+k=m at *
    cases m with
    | zero => omega
    | succ m =>
      rw [Siren.more,Siren.cycle,Siren.rear (m+1),Siren.rear m,List.append_assoc]
      rfl

theorem quietLoad (s n j : Nat) (h : j≤s) :
    current s n j true (rank s n)=packet tag (count s n) (trainOut j) := by
  have a := (timing s n j h).2.2.2.2
  let t := count s n-span s j-1
  have v : span s j+1+t=count s n := by unfold t;omega
  rw [show rank s n=4*span s j+(4+4*t) by unfold rank;omega,shift,load]
  change Siren.after (packet tag (span s j)
    (some true::(plain (zeros t)++trainOut j))) _=_
  rw [Siren.add _ 4,Siren.cycle,silence _ (by unfold span pad;omega),List.append_nil,
    skip,v]

theorem quietLoop (s n j k : Nat) (h : j≤s) :
    current s n j true (rank s n+12*k)=packet tag (count s n+3*k) (trainOut j) := by
  induction k with
  | zero => exact quietLoad s n j h
  | succ k ih =>
    rw [Nat.mul_succ 12,←Nat.add_assoc,shift,ih,echo _ (by unfold count; omega),
      Nat.mul_succ 3,Nat.add_assoc]

theorem ready (s n j : Nat) (h : j≤s) :
    current s n j false (rank s n)=packet tag (count s n) (Siren.train (volume s n)) := by
  obtain ⟨a,b,_⟩ := timing s n j h
  have f := train s n j (skips s n j)
  rw [a,b] at f
  exact f

end Rule30.Copper.GuardBatch
