import Rule30.CompassSirenOnset

/-!
The very first positive report is caused by an append of
0110, with all three unused slots and the entire surviving
word intact. Every previous compiled step has a negative test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren

open Pulse (Word)
open Plan (Target)
open Seal (state)
open CTS (initial next)

variable (p : Target)

def First (x : CTS.Config p.prog) (i : Nat) :=
  p.marked (after x i) ∧ ∀ k<i, ¬p.marked (after x k)

theorem earliest (w : Word) :
    Halts next p.marked (initial p.prog w) ↔ ∃ i, First p (initial p.prog w) i := by
  constructor
  · rintro ⟨i,h⟩
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases g : ∃ k<i, p.marked (after (initial p.prog w) k)
      · obtain ⟨k,lt,f⟩ := g
        exact ih _ lt f
      exact ⟨i,h,fun k lt a => g ⟨k,lt,a⟩⟩
  rintro ⟨i,h⟩
  exact ⟨i,h.1⟩

theorem reaches (j : Nat) (w : Word) (i : Nat) (h : First p (state p j w) i) :
    ∃ v, after (state p j w) i=state p (j+i) (true::v) ∧
      after (packet p j (plain w)) (4*i)=packet p (j+i) (some true::plain v) := by
  induction i generalizing j w with
  | zero =>
    have f : w.head?=some true := h.1.2
    cases w with
    | nil => contradiction
    | cons b w =>
      obtain rfl := Option.some.inj f
      exact ⟨w,rfl,rfl⟩
  | succ i ih =>
    cases w with
    | nil =>
      have f := h.1
      rw [after,Seal.frozen] at f
      simp [Target.marked,state] at f
    | cons b w =>
      have g : ¬p.marked (state p j (b::w)) := h.2 0 (by omega)
      have k : First p (state p (j+1) (w++Bell.emit p j b)) i := by
        rw [←Seal.consume]
        exact ⟨h.1,fun n a => h.2 (n+1) (by omega)⟩
      obtain ⟨v,e,f⟩ := ih _ _ k
      rw [show j+(i+1)=j+1+i by omega,show 4*(i+1)=4+4*i by omega,add _ 4,regular _ _ _ _ g]
      refine ⟨v,?_,f⟩
      rw [after,iterateSource,Seal.consume];exact e

theorem generated (w : Word) (i : Nat) (h : First p (initial p.prog w) i) :
    ∃ v, after (initial p.prog w) i=state p i (true::v) ∧
      after (start p w) (4*i)=packet p i (some true::plain v) ∧
      Bell.emit (target p) (4*i) true=flag ∧
      (after (start p w) (4*i+1)).tape=
        false::false::false::(encode v++flag) ∧
      after (start p w) (4*i+4)=packet p (i+1) (plain v++[none]) := by
  rw [Seal.begin] at h
  obtain ⟨v,e,f⟩ := reaches p 0 w i h
  rw [Nat.zero_add] at e f
  have hit := h.1
  rw [e] at hit
  rw [Seal.begin,source,e,f,add,add,f,opening,cycle,write,main,signal hit,join]
  exact ⟨v,rfl,rfl,rfl,rfl,rfl⟩

theorem exactFirst (w : Word) (i : Nat) (h : First p (initial p.prog w) i) (t : Nat) :
    alarm (after (start p w) t).tape=true ↔ 4*i<t := by
  rw [onset]
  constructor
  · rintro ⟨k,g,f⟩
    have d : i≤k := Nat.le_of_not_gt fun lt => h.2 k lt f
    omega
  exact fun g => ⟨i,g,h.1⟩

end Rule30.Rotor.Front.Pair.Compass.Siren
