import Rule30.CompassBellCrestClimbJoin

/-!
A nonzero offset modulo seven permits at most one further
reporting generation. After that all remaining tokens have
no active phase and there are no more marker positions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)
open Plan (Target erase)
open Aligned (colours roots after)

def Dead (r : Nat) (x : Letter) :=
  ∀ q : Phase,q.val%7=r →
    copies (atOne q x)=[] ∧ (atOne q x).val%7≠3

theorem offset (q : Phase) (x : Letter) : (tailAt q x).val%7=q.val%7 := by
  rcases x with _|(_|_) <;> revert q <;> decide +kernel

theorem endOffset (q : Phase) (u : Tape) : (finalPhase q u).val%7=q.val%7 := by
  induction u generalizing q with
  | nil => rfl
  | cons x u ih => rw [finalPhase,ih,offset]

theorem collision (q : Phase) (h : q.val%7≠0) (x : Letter) :
    ∀ y∈copies (atOne q x),Dead (q.val%7) y := by
  rcases x with _|(_|_) <;> unfold Dead <;> revert h q <;> decide +kernel

theorem debris (q : Phase) (h : q.val%7≠0) (u : Tape) :
    ∀ y∈output q u,Dead (q.val%7) y := by
  induction u generalizing q with
  | nil => simp [output,hits,writes]
  | cons x u ih =>
    intro y l
    rw [output,hits,writes,List.flatMap_cons,List.mem_append] at l
    rcases l with e|e
    · exact collision q h x y e
    simpa only [offset] using ih (tailAt q x) (by rw [offset];exact h) y e

theorem erases (q : Phase) (u : Tape) (h : ∀ x∈u,Dead (q.val%7) x) :
    output q u=[] ∧ markers (hits q u)=[] := by
  induction u generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons x u ih =>
    obtain ⟨a,b⟩ := h x (.head _) q rfl
    obtain ⟨v,t⟩ := ih (tailAt q x) (by
      intro y l;rw [offset];exact h y (.tail _ l))
    rw [output,hits,writes,List.flatMap_cons,a,List.nil_append,markers,
      List.filter_cons,if_neg (by simpa using b)]
    exact ⟨v,t⟩

def Spent (s : target.Frame) :=
  ∃ q u, Matches s q u ∧ (∀ x∈u,Dead (q.val%7) x)

theorem empty {s : target.Frame} (a : Spent s) :
    markers (roots target s)=[] ∧ Spent (target.advance s) := by
  obtain ⟨q,u,b,h⟩ := a
  have e := erases q u h
  rw [rootsOf b,e.2]
  exact ⟨rfl,_,_,move b,by rw [e.1];simp⟩

theorem spent {s : target.Frame} {q : Phase} {u : Tape} (a : Matches s q u) (h : q.val%7≠0) :
    Spent (target.advance s) :=
  ⟨_,_,move a,by rw [endOffset];exact debris _ h _⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
