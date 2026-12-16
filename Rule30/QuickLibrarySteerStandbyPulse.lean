import Rule30.QuickLibrarySteerStandbyClock

namespace Rule30.Quick.Seven.Library.Steer.Standby
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! A received high changes just its designated cell.
The first such high sets the latch. Later arrivals see a high
already on the same input pin. -/

def arrive (x : Row) (d : Request) (t : Nat) : Row :=
  fun i => if i=↑(pin t) then (x i || input d t) else x i

variable {x : Row} {t n z : Nat} {s : Bool} {d : Request}

theorem pinP (t : Nat) : 0<pin t ∧ pin t≤3 := by
  unfold pin;split <;> decide

theorem west (w : West x t) (d : Request) : West (arrive x d t) t := by
  intro k
  have h := pinP t
  rw [arrive,if_neg (by omega),w]

theorem atZero (x : Row) (d : Request) (t : Nat) : arrive x d t 0=x 0 := by
  have h := pinP t
  rw [arrive,if_neg (by omega)]

theorem data (e : t<18) (h : Has x 0 n z)
    (b : (t=3 ∨ t=7 ∨ t=9) → z.testBit (pin t)=ready (choose s d) t) :
    Has (arrive x d t) 0 n (forced (choose s d) t z) := by
  have p := (ends s d).2.2 ⟨t,e⟩
  dsimp only at p
  intro k l
  rw [arrive,forced,←h k l]
  by_cases r : k=pin t
  · subst k
    rw [if_pos (show (0:Int)+↑(pin t)=↑(pin t) by omega)]
    split
    · next a =>
      rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,p.1 a]
      simp
    next a =>
      cases u : input d t
      · simp
      have q := p.2 u
      rw [b q.1,q.2.resolve_left a];rfl
  rw [if_neg (show (0:Int)+↑k≠↑(pin t) by omega)]
  split
  · rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
    simp [r,Ne.symm r]
  rfl

theorem prefixOne (w : West x t) (h : Has x 0 n z) :
    Has x (-1) (n+1) ((drive t).toNat ||| (z <<< 1)) := by
  intro i l
  rw [Nat.testBit_or,Nat.testBit_shiftLeft]
  cases i with
  | zero =>
    have k : x (-1)=drive t := w 0
    rw [show -1+↑(0:Nat)=(-1:Int) by omega,k]
    cases drive t <;> rfl
  | succ i =>
    rw [decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel,h _ (by omega)]
    have q : (drive t).toNat<2^(i+1) :=
      Nat.lt_of_lt_of_le (show (drive t).toNat<2 by cases drive t <;> decide)
        (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤i+1 by omega))
    rw [Nat.testBit_lt_two_pow q,Bool.false_or,show -1+↑(i+1:Nat)=0+↑i by omega]

end Rule30.Quick.Seven.Library.Steer.Standby
