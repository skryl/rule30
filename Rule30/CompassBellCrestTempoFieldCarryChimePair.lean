import Rule30.CompassBellCrestTempoFieldCarryChimeExact

/-! The short branch examples couple all tests, edits and actual
head readings directly, including the growing live tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

open Recur.Tag (reports)

theorem twinGrowth (s : Bool) (n : Nat) :
    go (twin s) (origin s+16+64*n)=test (!s) n ∧
    (go (twin s) (origin s+16+64*n)).tape.length=64*(n+1) := by
  rw [plus,(ready s).1,count]
  exact ⟨rfl,repsLength _ _⟩

theorem branchHead (s : Bool) (n : Nat) :
    Recur.state (menu [false]) s (1+3*n)=(!s) := by
  rw [turned]
  have p := (returns [false] n).1
  rw [show 1+3*n=visit [false] n by rfl,p,show root [false]=true by rfl]
  cases s <;> rfl

theorem twinContacts (s : Bool) (n : Nat) :
    let k := 1+3*n
    let u := run (row s) (period*k+1100)
    let v := run (row s) (reply (row s) k)
    Contacts u (-1100) (!s) true ∧ firstRead u=(!s) ∧
    replyRead v=(!s,true) ∧ mark (row s) k=(!s) := by
  have p := (activated (menu [false]) s).1.facts (1+3*n)
  dsimp only at p
  rw [(activated _ _).2,branchHead,
    show menu [false] (1+3*n)=true by exact (letters [false] n).1] at p
  obtain ⟨f,g,_,a,b,c⟩ := p
  dsimp only [row,switched,firstRead,replyRead]
  rw [g,a,b,c,Bool.and_true,Bool.not_not]
  exact ⟨f,rfl,rfl,rfl⟩

theorem twinEdits (e f : Bool) (t : Nat) :
    observed [false] 1 e f t ↔ e=f ∧ ∃n,t=189740+447663*n := by
  rcases Nat.lt_trichotomy t (finish 1) with l|rfl|l
  · rw [ahead _ _ _ _ _ l,show seed [false]=row false by rfl,reportsTwin]
    unfold finish period at l
    exact iff_of_false (by rintro ⟨_,n,rfl⟩;omega) (by rintro ⟨_,n,rfl⟩;omega)
  · rw [rightNow,show current [false] 1=true by rfl,show menu [false] 1=true by rfl,
      and_iff_right rfl,and_iff_left ⟨0,rfl⟩]
    cases e <;> cases f <;> decide
  rw [afterEdit _ _ _ _ _ l,show switched [false] (e^^f)=row (e^^f) by rfl,reportsTwin]
  cases e <;> cases f <;> simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
