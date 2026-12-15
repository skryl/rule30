import Rule30.TwoReachFinishAlarm

/-!
After any number i of true decrements, the two starting values i
and i+T leave X=0 or T. Their final class agrees. At that point an
edit on just the X site exchanges halt and another INC Y. The
unchanged guard gives a fixed all-tick deadline in either case.
-/
namespace Rule30.Two.Reach.High.Finish.Select
open Ray (Table State)
open Rule30.Two.Feedback.Five (detector)
open Register (Reg swap)
open Pair (atStart source twice)

def table : Table 2 := fun q =>
  if q=0 then .decX 1 2 else if q=1 then .incY 0 else .halt

def entry (x y : Nat) : State 2 := ⟨0,x,y⟩
def offset (t : Nat) (b : Bool) := if b then 0 else t
def start (t i : Nat) (b : Bool) := entry (offset t b+i) t
def final (t i : Nat) (b : Bool) := entry (offset t b) (t+i)
def horizon (i : Nat) := 2*i+2

theorem one (x y : Nat) : twice table (entry (x+1) y)=entry x (y+1) := rfl

theorem transfer (x y i : Nat) :
    atStart table (entry (x+i) y) i=entry x (y+i) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [show x+(i+1)=x+1+i by omega,atStart,Pair.advance]
    change twice table (atStart table (entry (x+1+i) y) i)=_
    rw [ih,one,Nat.add_assoc]

theorem prior (i : Nat) : earlier (horizon i)=i := by unfold earlier horizon;omega

theorem present (t i : Nat) (b : Bool) :
    atStart table (start t i b) (earlier (horizon i))=final t i b := by
  rw [prior];exact transfer _ _ _

theorem flags (t i : Nat) (b : Bool) (h : 0<t) :
    origin t table (start t i b) (horizon i)=if b then 2 else 3 := by
  rw [origin,present]
  cases b <;> apply Fin.ext <;>
    simp [final,entry,code,flag,offset,Nat.ne_of_gt h]

theorem enabled (t i : Nat) (b : Bool) (h : 0<t) :
    (origin t table (start t i b) (horizon i)).val.testBit 1=true := by
  rw [flags _ _ _ h];cases b <;> rfl

theorem common (t i : Nat) (b : Bool) (h : 0<t) :
    aim t table (start t i b) (earlier (horizon i))=
    aim t table (start t i (!b)) (earlier (horizon i)) := by
  rw [aim,aim,present,present]
  cases b <;> simp [tag,final,entry,offset,(hidden _ h).1]

theorem answer (t i : Nat) (b : Bool) (h : 0<t) :
    yes table (start t i b) (horizon i) (halt table)=b := by
  have a := present t i b
  rw [prior] at a
  rw [yes,horizon,show 2*i+2=2*(i+1) by omega,Pair.advance]
  change halt table (twice table (atStart table (start t i b) i)).pc=b
  rw [a]
  cases b
  · simp [final,offset,entry,twice,step,table,halt,Nat.ne_of_gt h]
  rfl

theorem exchange (t i : Nat) (b : Bool) (h : 0<t) :
    output t table (start t i b) (horizon i) (halt table)
      (swap (origin t table (start t i b) (horizon i)))=(!b) := by
  have eq : swap (origin t table (start t i b) (horizon i))=
      origin t table (start t i (!b)) (horizon i) := by
    rw [flags _ _ _ h,flags _ _ _ h]
    cases b <;> rfl
  rw [eq,output,common _ _ _ h]
  exact (verdict t table (start t i (!b)) (horizon i) (halt table)).trans (answer _ _ _ h)

theorem alarm (t i : Nat) (b : Bool) (h : 0<t) (u : Nat) :
    let s := start t i b
    let n := horizon i
    (detector.fires (run ((install t table s n (halt table)).row []) u) ↔
      u=deadline t (0 : Ray.Label 2) n ∧ b=true) ∧
    (detector.fires (run (intervene t table s n (halt table)) u) ↔
      onset t (0 : Ray.Label 2) n+u=deadline t (0 : Ray.Label 2) n ∧ b=false) := by
  dsimp only
  rw [pulse,answer _ _ _ h,changed _ _ _ _ _ (enabled _ _ _ h),exchange _ _ _ h,
    Bool.not_eq_true']
  exact ⟨Iff.rfl,Iff.rfl⟩

end Rule30.Two.Reach.High.Finish.Select
