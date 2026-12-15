import Rule30.CompassBellCrestTempoFieldCarryChimeLoop

/-! The stream contains no computed state bits. The original input
letters are followed by the fixed periodic word 100. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

def tick (j : Nat) := decide (j%3=0)
def gap (j : Nat) := if j%3=0 then 34 else if j%3=1 then 18 else 12
def branch (a : Bool) (j : Nat) : Entry :=
  if j%3=0 then test a (j/3) else if j%3=1 then leave a (j/3) else back a (j/3)
def basePhase (a : Bool) (j : Nat) := Tag.phase a+2*(j%3)
def bar (a b : Bool) (n : Nat) := [a,b]++z (n-2)

theorem branchHeads (a : Bool) (i : Nat) :
    ∃v,branch a i=cfg (basePhase a i) (bar a (tick i) (gap i)++v) := by
  unfold branch basePhase tick gap
  rcases show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega with h|h|h
  · rw [h,if_pos rfl,if_pos rfl,test,reps,loop,List.append_assoc,Nat.mul_zero,Nat.add_zero]
    exact ⟨_,rfl⟩
  · rw [h,if_neg (by decide),if_pos rfl,if_neg (by decide),if_pos rfl,leave]
    exact ⟨_,rfl⟩
  rw [h,if_neg (by decide),if_neg (by decide),if_neg (by decide),if_neg (by decide),back]
  exact ⟨_,rfl⟩

theorem branchStep (a : Bool) (i : Nat) :
    go (branch a i) (gap i)=branch (Recur.result a (tick i)) (i+1) := by
  unfold branch tick gap
  rcases show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega with h|h|h
  · rw [h,show (i+1)%3=1 by omega,show (i+1)/3=i/3 by omega]
    cases a <;> exact testStep _ _
  · rw [h,show (i+1)%3=2 by omega,show (i+1)/3=i/3 by omega]
    cases a <;> exact leaveStep _ _
  rw [h,show (i+1)%3=0 by omega,show (i+1)/3=i/3+1 by omega]
  cases a <;> exact backStep _ _

def script (a : Bool) (w : Word) := cfg (Tag.phase a) (blocks a w++loop (reg a w))
def scene (a : Bool) (w : Word) (i : Nat) :=
  if w=[] then branch a i else script a w
def head (w : Word) (i : Nat) := w.head?.getD (tick i)
def span (w : Word) (i : Nat) := if w=[] then gap i else (piece (head w i)).length

theorem sceneZero (a : Bool) (w : Word) : scene a w 0=script a w := by
  rw [scene]
  split
  · subst w
    change cfg (Tag.phase a) (loop a++[])=cfg (Tag.phase a) ([]++loop a)
    simp
  rfl

theorem neutral (a b : Bool) (w : Word) :
    go (script a (b::w)) (piece b).length=script (Recur.result a b) w := by
  let v := blocks (Recur.result a b) w++loop (reg (Recur.result a b) w)
  have g := consume (Tag.phase a) (block a b) v
  rw [show batch (Tag.phase a) (block a b)=[] by cases a <;> cases b <;> decide,
    List.append_nil] at g
  rw [script,blocks,reg,List.append_assoc]
  cases a <;> cases b <;> exact g

theorem sceneHeads (a : Bool) (w : Word) (i : Nat) (l : w≠[] → i=0) :
    ∃v,scene a w i=cfg (basePhase a i) (bar a (head w i) (span w i)++v) := by
  cases w with
  | nil => exact branchHeads a i
  | cons b w =>
    rw [l (by simp),sceneZero,script,blocks,List.append_assoc]
    cases b <;> exact ⟨_,rfl⟩

theorem limits (w : Word) (i : Nat) : 12≤span w i ∧ span w i≤34 := by
  rw [span,gap]
  split
  · split <;> (try split) <;> omega
  have := Tag.range (head w i)
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
