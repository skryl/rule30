import Rule30.QuickStopCadenceContact

/-! For each of the eight three-bit prefixes, change only the
last input at site 54. It becomes the selection bit at the fourth
contact. Earlier support cells are identical within each pair. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence

open Triplet (Word before ended)

theorem switch (a b c : Bool) :
    encoding.row [a,b,c,true]=Triplet.flip (encoding.row [a,b,c,false]) 54 := by
  rw [encoded _ (by simp),encoded _ (by simp),row,row,
    show (54:Int)=1+↑(53:Nat) by decide,Triplet.one]
  apply congrArg seedRow
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem only (a b c : Bool) (i : Int) :
    encoding.row [a,b,c,true] i≠encoding.row [a,b,c,false] i ↔ i=54 := by
  rw [switch,Triplet.unique]

theorem fourth (a b c d : Bool) : before (start [a,b,c,d]) 4 := by
  intro j e
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl <;>
    cases a <;> cases b <;> cases c <;> cases d <;>
    unfold CTS.halted <;> decide

theorem launched (a b c d : Bool) :
    let w := [a,b,c,d]
    contact w 3 3=true ∧ contact w 3 30=d ∧ append (contact w 3)=d ∧
    tape (contact w 4)=(if b then [false,true] else []) ++
      (if d then [false,true] else []) := by
  have p := fourth a b c d
  obtain ⟨g,h,s,_⟩ := synchronization (j:=3) (by simp) p
  change contact [a,b,c,d] 3 3=true at g
  rw [if_pos g] at h
  dsimp only
  refine ⟨g,?_,?_,?_⟩
  · rw [h]
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  · rw [append,g,h]
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  rw [(inspect (by simp) p).1]
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem stop (a c : Bool) :
    (∀ t<120,run (encoding.row [a,false,c,false]) t 3=idle t) ∧
    ∀ t,reports (encoding.row [a,false,c,false]) t ↔ t=120 := by
  have e : ended (start [a,false,c,false]) 4 :=
    ⟨fourth _ _ _ _,by cases a <;> cases c <;> rfl⟩
  have q := (load [a,false,c,false] (by simp)).alarm e
  exact ⟨q.1,q.2.1⟩

end Rule30.Quick.Stop.Free.Port.Cadence
