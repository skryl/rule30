import Rule30.TwoRenewPipelineRevise

/-!
A packet and two consecutive sampled words suffice to decode both
natural values. The underflow pin handles the saturated debit of zero.
-/
namespace Rule30.Two.Renewal.Pipeline
open Binary (Mode credit debt Word number)
open Feedback.Five Feedback Recurrent

structure View where
  first : Word
  second : Word
  post : Row

namespace View

def amount (v : View) := if v.post 2 then 0 else number v.first
def zero (v : View) := v.post 3 || v.post 7
def residual (v : View) := if v.zero then 0 else number v.second

structure Live (v : View) (y : Row) (m : Mode) : Prop where
  written : v.second=minus v.first true
  complete : Held v.post y (label m)
  secondBorrow : spill m=decide (number v.first=0)

variable {v : View} {m : Mode} {y : Row}

theorem Live.underflow (h : Live v y m) : v.post 2=debt m := by
  have e : (packet (label m)).testBit 2=debt m := by cases m <;> rfl
  exact (h.complete.data 2 (by decide)).symm.trans e

theorem Live.signal (h : Live v y m) : v.zero=(debt m || spill m) := by
  have e : ((packet (label m)).testBit 3 || (packet (label m)).testBit 7)=
      (debt m || spill m) := by cases m <;> rfl
  rw [h.complete.data 3 (by decide),h.complete.data 7 (by decide)] at e
  exact e

theorem Live.correct (h : Live v y m) :
    v.zero=decide (v.amount=0) ∧ v.residual=v.amount-1 := by
  rw [residual,amount,h.signal,h.underflow,h.secondBorrow,h.written]
  cases debt m
  · have b := minus_balance v.first
    by_cases e : number v.first=0 <;> simp [e] at b ⊢ <;> omega
  simp

end View

def watch (x : Row) (k : Nat) : View where
  first := run x 3 2::sample (frame x 4) (k+1) 3 2
  second := run x 4 3::sample (frame x 4) (k+1) 4 3
  post := frame (frame x 4) (8*(k+1))

def revisedView (x : Row) (i n : Nat) : View where
  first := run x 3 2::modified (frame x 4) i (n+1) 0 2
  second := run x 4 3::modified (frame x 4) i (n+1) 1 3
  post := frame (resume (place (frame x 4) i)) (8*(n+1))

private theorem zero_iff (d : Bool) (w : Word) :
    decide (number ((!d)::w)=0)=(d && decide (number w=0)) := by
  rw [number,Bool.eq_iff_iff]
  cases d <;> simp <;> omega

theorem borrow_eq (c d : Bool) (w : Word) :
    spill (Binary.last w (Binary.initial c d))=
      decide (number ((!d)::transform w (Binary.initial c d))=0) := by
  rw [spill_exact,spill_first,zero_iff]

theorem changed_borrow_eq (c d e : Bool) (u v : Word) :
    spill (revisedExit u e v (Binary.initial c d))=
      decide (number ((!d)::revised u e v (Binary.initial c d))=0) := by
  rw [borrow_edit,spill_first,zero_iff]

theorem difference (d : Bool) (w : Word) :
    minus ((!d)::w) true=d::minus w d := by
  rw [minus_cons]
  cases d <;> rfl

end Rule30.Two.Renewal.Pipeline
