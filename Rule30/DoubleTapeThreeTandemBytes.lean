import Rule30.DoubleTapeThreeTandemTransfer

/-!
A direct byte translator, with a minimum of one byte per register.
The code depends only on the two supplied naturals and the initial
station trit. The two input tapes differ exactly at the entry pin.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem.Bytes
open Two.Feedback
open Five.PairLatch (value)
set_option Elab.async false

def digits (x : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => decide (x%2=1)::digits (x/2) n

theorem length (x n : Nat) : (digits x n).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [digits,List.length_cons,ih]

theorem split (x n k : Nat) : digits x (n+k)=digits x n++digits (x/2^n) k := by
  induction n generalizing x with
  | zero => simp [digits]
  | succ n ih =>
    rw [Nat.succ_add,digits,digits,List.cons_append,ih,
      Nat.div_div_eq_div_mul,Nat.mul_comm 2,←Nat.pow_succ]

theorem fit (x n : Nat) (b : x<2^n) : value (digits x n)=x := by
  induction n generalizing x with
  | zero => simp [digits,value];omega
  | succ n ih =>
    rw [Nat.pow_succ] at b
    rw [digits,value,ih _ (by omega)]
    by_cases p : x%2=1 <;> simp [p] <;> omega

def tape (x : Nat) : Bank where
  bits i := digits (x/2^(8*i)) 8
  width i := by rw [length];decide

theorem packed (x n : Nat) : (tape x).lower n=digits x (8*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Bank.lower,ih,Nat.mul_succ,split];rfl

def count (x : Nat) := x.log2/8+1
def bank (x : Nat) : Section := ⟨tape x,x.log2/8⟩
def pair (x y : Nat) : Test := ⟨bank x,bank y⟩

theorem wide (x : Nat) : (bank x).bits=digits x (8*count x) := packed _ _

theorem amount (x : Nat) : (bank x).amount=x := by
  rw [Section.amount,wide]
  exact fit _ _ (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold count;omega)))

theorem date (x y : Nat) : (pair x y).date=14646*(count x+count y)+9292 := by
  unfold Test.date pair Section.time bank Section.count count
  dsimp only
  omega

def source (x y : Nat) := List.replicate x false++List.replicate y true
def decode (w : List Bool) := pair (w.count false) (w.count true)
def code (q : State) := Test.encoder decode (fun _ => q)

theorem decoded (x y : Nat) : decode (source x y)=pair x y := by
  simp [decode,source,List.count_replicate]

theorem physical (x y : Nat) (q : State) :
    (code q).row (source x y)=(pair x y).input q := by
  rw [code,Test.physical,decoded]

theorem pin (x y : Nat) (j : Int) :
    (code 0).row (source x y) j≠(code 2).row (source x y) j ↔ j= -2 := by
  rw [physical,physical,Test.pin]

theorem size (x y : Nat) (q : State) :
    ((code q).data (source x y)).length=
      Report.End.size (14646*(count x+count y)+17372) := by
  simp only [code,Test.encoder,Report.End.encoder,List.length_ofFn,decoded]
  rw [Report.End.date_time,Test.terminal_date,date,Nat.add_assoc]

theorem exact_time (x y t : Nat) :
    Bank.alarm.fires (run ((code 2).row (source x y)) t) ↔
      t=14646*(count x+count y)+9292 ∧ min x 2≤y := by
  rw [physical,Test.exact_time,date]
  simp only [pair,amount]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem.Bytes
