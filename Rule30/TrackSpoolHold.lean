import Rule30.TrackSpoolCut

/-! Exact persistence and cancellation tests. With one diagnostic change
to any subset of the Y highs, the corresponding independent choices are
still present on those same rays at all later X and Y samples. The
same period law limits the interpretation of a cascade of single cuts. -/
namespace Rule30.TrackSpool
open RingScan
set_option Elab.async false

variable {p q n i j m r : Nat}

theorem retention (x : Tape) (h : r≤n) (l : n≤m) (v : i<n) :
    atTime x (date m r-date n r) i=x i := by
  have a := Nat.lt_two_pow_self (n:=n)
  have b : 2^n≤2^m := Nat.pow_le_pow_right (by decide) l
  have c := cyclic x (date m r-date n r) n i v
  rw [show date m r-date n r+2^n=0+2^m by unfold date;omega,
    cyclic _ _ _ _ (by omega)] at c
  rw [run_eq,←c];rfl

theorem sameX (x : Tape) (l : n≤m) (v : i<start n) :
    atTime x (xDate m-xDate n) i=x i :=
  retention x (by unfold start at *;omega) (by unfold start;omega) v

theorem sameY (x : Tape) (l : n≤m) (v : i<start (n*2)) :
    atTime x (yDate m-yDate n) i=x i :=
  retention x (by unfold start at *;omega) (by unfold start;omega) v

theorem yToX (x : Tape) (l : n≤m) (v : i<start (n*2)) :
    atTime x (xDate (m*2)-yDate n) i=push x i := by
  have e : yDate n≤yDate m := by
    unfold yDate date
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by unfold start;omega)) _
  have a := sameY (push x) l v
  rw [next (by unfold start at *;omega),show yDate m+1-yDate n=1+(yDate m-yDate n) by omega,
    run_eq,steps_add,show steps x 1=push x from rfl,←run_eq]
  exact a

def write (x keep : Tape) : Tape := fun i =>
  if i%6=0 then x i && keep i else x i
def changed (n : Nat) (keep : Tape) := write (view n true) keep

theorem value (keep : Tape) (v : i<start (n*2)) :
    changed n keep i=(decide (i%6=0) && keep i) := by
  have a : 8≤start (n*2) := by unfold start at *;omega
  have b : view n true i=Y i := by
    change atTime spike (date (start (n*2)) 8) i=_
    rw [observe _ _ _ _ a v,show passes spike 8=Y from base true]
  rw [changed,write,b,Y]
  split <;> simp_all

theorem transfer (keep : Tape) (v : i<start (n*2)) :
    push (changed n keep) i=
      (decide (i%6<3) && keep (i-i%6)) := by
  match i with
  | 0 => rw [push,value keep v];rfl
  | 1 => rw [push,value keep v,value keep (by omega)];simp
  | i+2 =>
    rw [push,value keep v,value keep (by omega),value keep (by omega)]
    rcases show i%6=0 ∨ i%6=1 ∨ i%6=2 ∨ i%6=3 ∨ i%6=4 ∨ i%6=5 by omega with h|h|h|h|h|h
    all_goals simp only [show (i+2)%6=(i%6+2)%6 by omega,show (i+1)%6=(i%6+1)%6 by omega,h]
    all_goals simp
    all_goals congr 1 <;> omega

theorem choices (keep : Tape) (l : n≤m) (v : i<start (n*2)) (h : i%6=0) :
    atTime (changed n keep) (yDate m-yDate n) i=keep i ∧
    atTime (changed n keep) (xDate (m*2)-yDate n) i=keep i := by
  rw [sameY _ l v,yToX _ l v,value _ v,transfer _ v,h]
  simp

theorem unchanged (hn : 0<n) (v : q<start n) (ne : p≠q) :
    atTime (cut n p) 1 q=view n false q := by
  have a := later hn
  rw [cut,following,show yDate n-xDate n+1=yDate n+1-xDate n by omega,←next hn,
    sameX _ (by omega) v,replace,if_neg (Ne.symm ne)]

end Rule30.TrackSpool
