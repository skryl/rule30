import Rule30.BobbinRelayRailCountReset

/-!
A one-cell causal test at the generated instruction contact. The
loaded continuation is preserved. One fresh bit can select either
increase or clear. A low forced at the probe erases an arbitrary
positive count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
open RingScan Carry Shadow.Control
set_option Elab.async false

variable {x s : Tape} {n k : Nat} {b : Bool}

theorem unchanged (x : Tape) (n : Nat) (v : Bool) (j : Nat) :
    trace (replace x n v) n j=trace x n j := by
  have a : ∀ i<n,drop (replace x n v) 0 i=drop x 0 i := by
    intro i hi;rw [Hidden.zero,Hidden.zero,replace,if_neg (by omega)]
  rw [show n=0+n by omega,step,step,begin,begin,Nat.zero_add,cover a]

theorem replacePanel (e : drop x n=panel b s) (v : Bool) :
    drop (replace x n v) n=panel v s := by
  funext i
  rw [drop,replace,show x (n+i)=_ from congrFun e i]
  match i with
  | 0 => rw [if_pos (Nat.add_zero n),panelBit]
  | 1 | 2 | 3 =>
    rw [if_neg (by omega)]
    all_goals cases b <;> cases v <;> rfl
  | i+4 =>
    simp only [if_neg (show n+(i+4)≠n by omega),panel,Rec.concat,
      if_neg (show ¬i+4<4 by omega)]

theorem forceClear (h : Ready x n k (probe s)) :
    Ready (replace (passes x 8) n false) (n+32) 0 s :=
  clear (replacePanel (normal h) false)

theorem forceChoice (h : Ready x n k (block b s)) (v : Bool) :
    Ready (replace (passes x 8) (n+28) v) (n+60) (select k v) s := by
  have t := append (s:=instruction b s) h
  have e := replacePanel (program t) v
  cases v with
  | false => exact clear (n:=n+28) e
  | true =>
    apply retain (n:=n+28) e
    rw [unchanged];exact remaining t.profile

theorem origin (s : Tape) (b : Bool) : block b s 28=b := by cases b <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
