import Rule30.ForwardLoomRecallSwitch

/-! At phase two the same local four-site read tests whether the
append actually happened. The ordinary 0001 appears on this return
precisely when a generated 01 was present. -/
namespace Rule30.ForwardLoom.Recall
open Seam Watched Watched.Control

def result (X : Row) := if X 2 then [] else returned X

variable {u : Word} {n : Nat} (a : Prefix u true n)
include a

theorem destination (b c : Bool) (v : Word) (p : Rail) :
    let X := run (writer (u++b::c::v) p) (20*u.length+20)
    returned X=[false,false,!b,b] := by
  have e := a.snoc (b:=b) (by cases b <;> rfl)
  have m := holdsValue e
  have t := arrive e (c::v) p
  rw [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
    Nat.mul_succ] at t
  dsimp only
  rw [t,returned]
  obtain ⟨f,g,h⟩ := m.bits
  change [false,(value (u++[b])).testBit 0,(value (u++[b])).testBit 1,
    (value (u++[b])).testBit 2]=_
  rw [f,g,h];cases b <;> rfl

theorem produced (b c : Bool) (v : Word) (p : Rail) :
    let w := u++b::c::v
    let X := run (writer w p) (20*u.length+20)
    let t := 4*w.length+2*(u.length+n)
    result X=issued (after (beginAt w) (t+1)) ∧ result X=(if b then Seam.loop else []) ∧
      (returned X=Seam.loop ↔ b=true) := by
  let X := run (writer (u++b::c::v) p) (20*u.length+20)
  have r : returned X=[false,false,!b,b] := destination a b c v p
  have h : X 2=(!b) := (List.cons.inj (List.cons.inj (List.cons.inj r).2).2).1
  dsimp only
  rw [combine,placed a]
  change result X=_ ∧ result X=_ ∧ (returned X=_ ↔ _)
  rw [result,h,r]
  cases b
  · exact ⟨rfl,rfl,by decide⟩
  exact ⟨rfl,rfl,by decide⟩

end Rule30.ForwardLoom.Recall
