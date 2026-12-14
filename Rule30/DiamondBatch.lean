import Rule30.DiamondAfter

/-!
Replace any collection of first writes at their ordinary dates,
one pair per instruction. The resulting entire row equals an
ordinary orbit with the corresponding initial bit flips. The
operation is simultaneous across the two data at one instruction,
and sequential across instructions.
-/
namespace Rule30.Diamond
open Forward (put)

def combine (p q : Program) (n : Nat) : Program :=
  fun i => if i<n then q i else p i

theorem append (p q : Program) (n : Nat) :
    alter (combine p q n) n (q n)=combine p q (n+1) := by
  funext i
  by_cases eq : i=n
  · subst i
    rw [alter,if_pos rfl,combine,if_pos (by omega)]
  rw [alter,if_neg eq,combine,combine]
  by_cases lt : i<n
  · rw [if_pos lt,if_pos (by omega)]
  rw [if_neg lt,if_neg (by omega)]

/-- At 48 ticks complement just the cells on which the two raw
operand pairs differ. No control or answer is used to choose them. -/
def flip (r : Row) (j : Int) (d e : Data) : Row :=
  let s := run r 48
  let a := s (j-41) ^^ d.1 ^^ e.1
  let b := s (j+47) ^^ d.2 ^^ e.2
  put (put s (j-41) a) (j+47) b

def batch (p q : Program) (c : Bool) : Nat → Row
  | 0 => seed p c
  | i+1 => run (flip (batch p q c i) (index i) (p i) (q i)) 240

theorem batch_write (p q : Program) (c : Bool) (i : Nat)
    (ih : batch p q c i=entry (combine p q i) c i) :
    flip (batch p q c i) (index i) (p i) (q i)=
      run (seed (combine p q (i+1)) c) (clock i+48) := by
  let s := combine p q i
  let x := eval s c i
  have a : Ready (entry s c i) (index i) x (skip s i) := orbit s c i
  have b := written a
  rw [show skip s i 0=p i by simp [s,skip,combine]] at b
  rw [ih,← append]
  change flip (entry s c i) (index i) (p i) (q i)=
    run (seed (alter s i ((q i).1,(q i).2)) c) (clock i+48)
  rw [at_write,flip]
  rw [b.1,b.2,
    show ((p i).1 ^^ (p i).1 ^^ (q i).1)=(q i).1 by cases (p i).1 <;> cases (q i).1 <;> rfl,
    show (updated x (p i).2 ^^ (p i).2 ^^ (q i).2)=updated x (q i).2 by
      cases x <;> cases (p i).2 <;> cases (q i).2 <;> rfl]
  rfl

theorem exact_batch (p q : Program) (c : Bool) (i : Nat) :
    batch p q c i=entry (combine p q i) c i := by
  induction i with
  | zero =>
    rw [batch,show combine p q 0=p by funext j;simp [combine]]
    rfl
  | succ i ih =>
    rw [batch,batch_write p q c i ih,← run_add,entry,
      show clock i+48+240=clock (i+1) by unfold clock;omega]

theorem uninterrupted (p q : Program) (c : Bool) (n : Nat) (t : Nat) :
    run (batch p q c n) t=run (seed (combine p q n) c) (clock n+t) := by
  rw [exact_batch,entry,run_add]

theorem batch_live (p q : Program) (c : Bool) (n : Nat) :
    Ready (batch p q c n) (index n) (eval q c n) (skip p n) := by
  have a := orbit (combine p q n) c n
  rw [show eval (combine p q n) c n=eval q c n by
    apply eval_eq
    intro i hi
    exact if_pos hi,
    show skip (combine p q n) n=skip p n by funext i;rw [skip,skip,combine,if_neg (by omega)]] at a
  rw [exact_batch]
  exact a

end Rule30.Diamond
