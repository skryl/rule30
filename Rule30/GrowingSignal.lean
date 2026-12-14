import Rule30.GrowingDiagonal

/-!
The moving end of the growing word transmits a bit. Only the second
high bit of the four most recent digits matters for the next appended
block. A physical one-site substitution there redirects every later
block. This is independent of the length or contents of the prefix.
-/
namespace Rule30.Diagonal.GrowingWord
open Sections

/-- The prefix can be entirely arbitrary. Two bits are recorded in the
high positions of the first two new digits. -/
def line (a b : Bool) := append [(a,true),(b,true),two,two] stock
def pulse (b : Bool) := line (!b) b

theorem clear (a b : Bool) : drop (line a b) 4 = stock := by
  funext i
  exact beyond [(a,true),(b,true),two,two] _ i

theorem scan_drop (u : Tape) (k : Nat) :
    drop (turn u) k = scan (Sweep.carry (turn u) k) (drop u k) := by
  cases k with
  | zero =>
    have h (v : Tape) : drop v 0 = v := by funext i; simp [drop]
    rw [h,h,start];rfl
  | succ k => exact cut u k

/-- Neither the first high bit nor anything preceding it can affect the
new selector. The new command uses the second high bit. -/
theorem choose (q : Digit) (a b : Bool) :
    last q [(a,true),(b,true),two,two] = (!b,true) := by
  rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem shift (u : Tape) (k : Nat) :
    drop u (k+4) = drop (drop u k) 4 := by
  funext i
  simp [drop,Nat.add_assoc]

theorem forwards {u : Tape} {k : Nat} {a b : Bool} (h : drop u k = line a b) :
    drop (turn u) (k+4) = pulse b := by
  rw [shift,scan_drop,h,line,split,choose,fresh]
  let v := write (Sweep.carry (turn u) k) [(a,true),(b,true),two,two]
  have len : v.length = 4 := length_write _ _
  have e : append (more (!b,true)) stock = pulse b := by cases b <;> rfl
  rw [e]
  funext i
  exact (show (append v (pulse b)) (4+i) = _ by rw [← len,beyond])

variable {x : Row} {n k : Nat} {a b : Bool}

theorem advance (h : Blank x) (mark : drop (pairAt x n) k = line a b) :
    drop (pairAt x (n+1)) (k+4) = pulse b := by
  rw [h.advance]
  exact forwards mark

theorem relay (h : Blank x) (mark : drop (pairAt x n) k = pulse b) (r : Nat) :
    drop (pairAt x (n+r)) (k+4*r) = pulse b := by
  induction r with
  | zero => simpa using mark
  | succ r ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
    exact advance h (a:=!b) ih

theorem signal (x : Row) (mark : drop (pairAt x n) k = line a b) :
    run x (n+k) ((n:Int)-k-1) = a ∧
    run x (n+k+1) ((n:Int)-k-2) = b := by
  have e := congrFun mark 0
  have f := congrFun mark 1
  rw [drop,Nat.add_zero] at e
  rw [drop] at f
  have v := Sweep.read_site x n k false
  have w := Sweep.read_site x n (k+1) false
  rw [e] at v
  rw [f,← Nat.add_assoc] at w
  exact ⟨v, by simpa only [Sweep.site,Bool.false_eq_true,if_false,
    show (n:Int)-↑(k+1)-1=(n:Int)-k-2 by omega] using w⟩

/-- Substituting one of the two data cells preserves the entire
previous input. The two alternate carries agree again at digit 2. -/
theorem splice_after {u : Tape} (input : drop u k = stock)
    (out : drop (turn u) k = line a b) (c : Bool) (i : Nat) (ne : i ≠ k+1) :
    Sweep.splice u (k+1) (c,true) i = turn u i := by
  by_cases pre : i < k+1
  · exact Sweep.splice_before _ _ _ _ pre
  induction i with
  | zero => omega
  | succ i ih =>
    rw [Sweep.splice_step _ _ _ _ ne,turn,Sweep.carry]
    by_cases e : i = k+1
    · subst i
      have m : u (k+1+1) = one := congrFun input 2
      have t : turn u (k+1) = (b,true) := congrFun out 1
      rw [Sweep.splice_at,m,t]
      cases c <;> cases b <;> rfl
    · rw [ih e (by omega)]

theorem switch_first (h : Blank x) (input : drop (pairAt x n) k = stock)
    (mark : drop (pairAt x (n+1)) k = line a b) (c : Bool) :
    drop (Sweep.branch x (n+1) (k+1) (c,true) (n+1)) k = line a c := by
  rw [Sweep.changed h]
  rw [h.advance] at mark
  funext i
  rw [drop]
  by_cases p : i=1
  · subst i; rw [Sweep.splice_at]; rfl
  rw [splice_after input mark c _ (by omega)]
  have step := congrFun mark i
  rw [drop] at step
  rw [step]
  match i with
  | 0 => rfl
  | 1 => contradiction
  | i+2 => rfl

theorem redirected (h : Blank x) (input : drop (pairAt x n) k = stock)
    (mark : drop (pairAt x (n+1)) k = line a b) (c : Bool) (r : Nat) :
    drop (Sweep.branch x (n+1) (k+1) (c,true) (n+1+(r+1))) (k+4*(r+1)) = pulse c := by
  induction r with
  | zero =>
    rw [← Nat.add_assoc,Sweep.subsequent h (by omega)]
    exact forwards (switch_first h input mark c)
  | succ r ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc,Sweep.subsequent h (by omega)]
    exact forwards (a:=!c) ih

end Rule30.Diagonal.GrowingWord
