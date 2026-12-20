import Rule30.RingCompile

/-!
Insert a new finite word in front of existing memory. Its delayed
image is calculated from that word alone. Up to its release, every
scheduled inverse scan of the older memory is exactly the one it
would have received in isolation.
-/
namespace Rule30.RingRelease
open RingScan
set_option Elab.async false
set_option maxHeartbeats 700000

abbrev Word := List Bool

def tape (w : Word) : Tape := fun i => w[i]?.getD false
def put (m : Nat) (x y : Tape) : Tape := fun i => if i<m then x i else y (i-m)
def span (d : Nat) (w : Word) := w.length + 2*d + 2
def add (d : Nat) (w : Word) (y : Tape) := put (span d w) (steps (tape w) d) y

theorem left {m i : Nat} (x y : Tape) (h : i<m) : put m x y i=x i := if_pos h
theorem right (m : Nat) (x y : Tape) (i : Nat) : put m x y (m+i)=y i := by
  rw [put,if_neg (by omega),show m+i-m=i by omega]

theorem zeros (w : Word) (t i : Nat) (l : w.length+2*t≤i) :
    steps (tape w) t i=false := by
  rw [local_steps (x:=tape w) (y:=dark) t i (by
    intro k _ le;rw [tape,List.getElem?_eq_none (by omega)];rfl),dark_fixed];rfl

theorem cross (m : Nat) (x y : Tape) (a : x m=false) (b : x (m+1)=false) :
    push (put (m+2) x y)=put (m+2) (push x) (push y) := by
  funext i
  by_cases p : i<m+2
  · rw [left _ _ p]
    match i with
    | 0 => rw [push,push,left _ _ p]
    | 1 => rw [push,push,left _ _ p,left _ _ (by omega)]
    | i+2 => rw [push,push,left _ _ p,left _ _ (by omega),left _ _ (by omega)]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt p)
  rw [right]
  match i with
  | 0 =>
    change (put (m+2) x y (m+2) ^^ (put (m+2) x y (m+1) || put (m+2) x y m))=y 0
    rw [show put (m+2) x y (m+2)=y 0 from right _ _ _ 0, left _ _ (by omega),
      left _ _ (by omega),b,a];simp
  | 1 =>
    change (put (m+2) x y (m+2+1) ^^ (put (m+2) x y (m+2) || put (m+2) x y (m+1)))=(y 1 ^^ y 0)
    rw [right,show put (m+2) x y (m+2)=y 0 from right _ _ _ 0,left _ _ (by omega),b];simp
  | i+2 =>
    rw [←Nat.add_assoc,push,push,Nat.add_assoc (m+2) i 2,Nat.add_assoc (m+2) i 1,right,right,right]

theorem release (d : Nat) (w : Word) (y : Tape) (r : Nat) (le : r≤d) :
    passes (add d w y) r=put (span d w) (steps (tape w) (d-r)) (passes y r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [passes,ih (by omega),passes]
    let v := steps (tape w) (d-(r+1))
    have h : steps (tape w) (d-r)=push v := by
      rw [show d-r=d-(r+1)+1 by omega,steps]
    have e := cross (w.length+2*d) v (scan (passes y r)) (zeros _ _ _ (by omega))
      (zeros _ _ _ (by omega))
    rw [invert] at e
    rw [h,span,←e,recover]

theorem untouched (d : Nat) (w : Word) (y : Tape) (r i : Nat) (le : r≤d) :
    passes (add d w y) r (span d w+i)=passes y r i := by rw [release _ _ _ _ le,right]

theorem openWord (d : Nat) (w : Word) (y : Tape) :
    passes (add d w y) d=put (span d w) (tape w) (passes y d) := by
  rw [release _ _ _ _ (by omega),Nat.sub_self];rfl

theorem repeats (x : Tape) (r m i : Nat) (h : i<m) :
    passes x (r+2^m) i=passes x r i := by
  rw [passes_add]
  let u := passes x r
  have g := cyclic (passes u (2^m)) 0 m i h
  rw [Nat.zero_add,cancel] at g
  exact g.symm

end Rule30.RingRelease
