import Rule30.CopperGuardForkEncoding
import Rule30.CompassSirenGrow

/-!
An unmarked input at phase 1 writes 01. On 010 its generated
one reaches phase 0 and triggers Siren. Appending a single low
to the input makes that same one productive at phase 1 forever.
-/
namespace Rule30.Copper.GuardRetry
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

def tag : Plan.Target where
  prog := ⟨2,by decide,fun i => if i.val=0 then [] else [false,true]⟩
  mark := ⟨0,by decide⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then [] else [false,true]).length≤2
    split <;> decide

def source (b : Bool) : Word :=
  if b then [false,true,false,false] else [false,true,false]
def start (b : Bool) := CTS.initial tag.prog (source b)
def program := (Siren.target tag).prog
def input (b : Bool) := Siren.encode (source b)
def current (b : Bool) := state program (input b)

theorem initial : (Siren.after (start false) 3).tape=[false,true] ∧
    (Siren.after (start true) 4).tape=[false,true] := ⟨rfl,rfl⟩

theorem trigger : Siren.First tag (start false) 4 := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  intro i h a
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · have : some false=some true := a.2
    contradiction
  · exact (show (1:Nat)≠0 by decide) (congrArg Fin.val a.1)
  · have : some false=some true := a.2
    contradiction
  have : some false=some true := a.2
  contradiction

theorem steady (n : Nat) : Siren.after (start true) (4+2*n)=Siren.after (start true) 4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Siren.add _ (4+2*n),ih]
    rfl

theorem quiet (i : Nat) : ¬tag.marked (Siren.after (start true) i) := by
  intro a
  by_cases h : i<4
  · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
    · have : some false=some true := a.2
      contradiction
    · exact (show (1:Nat)≠0 by decide) (congrArg Fin.val a.1)
    · have : some false=some true := a.2
      contradiction
    have : some false=some true := a.2
    contradiction
  let n := (i-4)/2
  have e : i=4+2*n ∨ i=4+2*n+1 := by unfold n;omega
  rcases e with e|e
  · rw [e,steady] at a
    have : some false=some true := a.2
    contradiction
  rw [e,Siren.add _ (4+2*n),steady] at a
  exact (show (1:Nat)≠0 by decide) (congrArg Fin.val a.1)

theorem marked (b : Bool) : Halts CTS.next tag.marked (start b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨4,trigger.1⟩ rfl
  exact iff_of_false (fun ⟨i,a⟩ => quiet i a) (by decide)

theorem noBurst (i : Nat) : ¬Siren.Burst (current true i).tape := by
  intro h
  have e := (Siren.onset tag (source true) i).mp ((Siren.test _).mpr h)
  obtain ⟨j,_,a⟩ := e
  exact quiet j a

end Rule30.Copper.GuardRetry
