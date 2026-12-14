import Rule30.Quad.ParityRelay

/-!
One replacement at a silent visit changes the next detector and
specifies the entire future row. A second trace of the changed bit
remains at an explicit growing address under ordinary evolution.
-/
namespace Rule30.Quad.Parity
open Fresh (assign)
open Compact (alarm)

def edit (a : Nat) (v : Bool) := a ^^^ (a.testBit 0 ^^ v).toNat

theorem edited (a i : Nat) (v : Bool) :
    (edit a v).testBit i=if i=0 then v else a.testBit i := by
  rw [edit,Nat.testBit_xor]
  by_cases h : i=0
  · rw [if_pos h,h]
    cases a.testBit 0 <;> cases v <;> decide
  have e : (a.testBit 0 ^^ v).toNat<2^i :=
    Nat.lt_of_lt_of_le (show (a.testBit 0 ^^ v).toNat<2^1 by cases a.testBit 0 ^^ v <;> decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [if_neg h,Nat.testBit_lt_two_pow e,Bool.xor_false]

theorem change (a : Nat) (v : Bool) :
    assign (Tap.seed a) 15 v=Tap.seed (edit a v) := by
  apply Tap.unique
  · apply (Tap.prepared a).replace
    intro j hj
    rw [assign,if_neg (by omega)]
  intro i
  rw [edited,assign,Tap.word]
  simp only [show ((15:Int)+↑i=15)=(i=0) by apply propext;omega]

def pulse (a n : Nat) (v : Bool) := assign (run (seed a) (n*272+254)) 15 v
def branch (a n : Nat) (v : Bool) := forward (edit (back (value a n)) v)

variable {a n : Nat}

theorem resume (ok : quiet a n) (v : Bool) (m : Nat) :
    run (pulse a n v) (18+m*272)=seed (value (branch a n v) m) := by
  rw [pulse,run_add,run_add,whole,land _ (low ok),change,launch,whole]
  rfl

theorem continuation (ok : quiet a n) (v : Bool) (t : Nat) :
    alarm.fires (run (pulse a n v) (18+t)) ↔
      ∃ m, t=date m ∧ value (branch a n v) m%2=0 := by
  rw [pulse,run_add,run_add,whole,land _ (low ok),change,launch,reports]
  rfl

theorem archive (a n : Nat) (t : Nat) :
    Rightmost (run (pulse a n false) t) (run (pulse a n true) t) (15+↑t) := by
  apply Rightmost.after
  constructor
  · simp [pulse,assign]
  intro j hj
  rw [pulse,pulse,assign,assign,if_neg (by omega),if_neg (by omega)]

theorem stored (ok : quiet a n) (m : Nat) :
    let b := value (branch a n false) m
    let c := value (branch a n true) m
    b.testBit (31+m*272)≠c.testBit (31+m*272) ∧
    ∀ j>31+m*272, b.testBit j=c.testBit j := by
  dsimp
  have h := archive a n (18+m*272)
  rw [resume ok,resume ok,show (15:Int)+↑(18+m*272)=2+↑(31+m*272) by omega] at h
  constructor
  · rw [word,word];exact h.1
  intro j hj
  rw [word,word];exact h.2 _ (by omega)

theorem untouched (ok : quiet a n) :
    pulse a n ((value a (n+1)).testBit 0)=run (seed a) (n*272+254) := by
  funext j
  rw [pulse,assign]
  split
  · subst j;exact (transfer ok).2.1.symm
  rfl

theorem reversed (ok : quiet a n) :
    let r := pulse a n (!(value a (n+1)).testBit 0)
    (∀ j, r j≠run (seed a) (n*272+254) j ↔ j=15) ∧
    (alarm.fires (run r 19) ↔ ¬alarm.fires (run (seed a) (date (n+1)))) := by
  dsimp
  constructor
  · intro j
    rw [pulse,assign]
    split
    · subst j;rw [(transfer ok).2.1];simp
    simp_all
  have e := (direct ok (!(value a (n+1)).testBit 0)).2.2.2.2.1 19 (by decide)
  rw [pulse,e,(transfer ok).2.2.2,(transfer ok).2.1]
  simp

end Rule30.Quad.Parity
