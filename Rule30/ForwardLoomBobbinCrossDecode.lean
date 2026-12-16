import Rule30.ForwardLoomBobbinCrossRun

/-! Every matching term selects the same second continuation.
The promise of at most one match is needed only at release. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Cross
open HiddenTile.Ivy.Fifo (Word line)
open Action (act below)
set_option Elab.async false

def trigger (u : Tape) (xs : Row) : State := ⟨0,[3]++u++core xs⟩

theorem ready (n : Nat) (s t : State) (xs : Row) :
    turns (scan 0 (seed n s t xs)) n=trigger (decoder.program s t) (row n xs) := by
  have h := Release.ready (renew n _ xs (decoder.codeSize s t).1)
  have r (u : Tape) (ys : Row) :
      [3]++card u false ys++[3,3,3,3]=[3]++u++core ys := by
    rw [card,front,last,Switch.restore,Switch.restore]
    simp only [core,List.append_assoc]
    rfl
  rw [initial,Nat.sub_self,show Release.change 0 false=false from rfl,r] at h
  exact h

theorem route (u v : Tape) (xs : Row) (h : hits xs≤1)
    (g : Switch.Holds (path (found xs)) u v) :
    turns (trigger u xs) 7=⟨cursor (found xs),v⟩ := by
  let b := found xs
  have p : act [3] (arriving b)=path b := by cases b <;> rfl
  have q : below [3] (arriving b)=[] := by cases b <;> rfl
  have x : act ([3]++u) (arriving b)=path b := by rw [Action.append,p,g.1]
  have y := Scale.joined x (controls xs h).1
  rw [Action.below.product,p,q,g.2,(controls xs h).2,List.append_nil,
    show (arriving b).length=7 by cases b <;> rfl] at y
  exact y

theorem run (n : Nat) (s t : State) (xs : Row) (h : hits (row n xs)≤1) :
    turns (scan 0 (seed n s t xs)) (n+8)=(if found (row n xs) then t else s) := by
  rw [turns.add,ready,turns,route _ _ _ h (decoder.select s t _)]
  exact Exact.unlock _ _

def install (n : Nat) (x y : Word) (xs : Row) := seed n (scan 0 x) (scan 0 y) xs

theorem selected (n : Nat) (x y : Word) (xs : Row) (h : hits (row n xs)≤1) :
    turns (scan 0 (install n x y xs)) (n+8)=scan 0 (if found (row n xs) then y else x) := by
  rw [install,run _ _ _ _ h]
  cases found (row n xs) <;> rfl

theorem continuation (n : Nat) (x y : Word) (xs : Row) (h : hits (row n xs)≤1) (k : Nat) :
    let w := install n x y xs
    let v := if found (row n xs) then y else x
    let d := stamp w (n+9)
    phase (d+k)=phase (v.length+k) ∧ line source w (d+k)=line source v (v.length+k) :=
  Switch.after (Switch.copy (selected n x y xs h)) k

theorem exit (n : Nat) (x y : Word) (xs : Row) (h : hits (row n xs)≤1) :
    (∃k,line source (install n x y xs) k=[]) ↔
      (∃k,line source (if found (row n xs) then y else x) k=[]) := by
  rw [halt,halt,Depth.drop _ (n+8),selected _ _ _ _ h]

end Rule30.ForwardLoom.Bobbin.Fifo.Cross
