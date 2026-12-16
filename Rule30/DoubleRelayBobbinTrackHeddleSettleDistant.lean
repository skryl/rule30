import Rule30.DoubleRelayBobbinTrackHeddleSettlePort
import Rule30.DoubleRelayBobbinTrackHeddleHoldAlarm

/-! Delayed handoff from an independent initial digit to one
generated eastern site on the settled register. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Settle
open Packet
open Center.Reverse (word short)
set_option Elab.async false
set_option exponentiation.threshold 1024

def payload (b : Bool) := 0x219f70997a/4+b.toNat*2^390

def board (east : Row) (b : Bool) := patch 1035 (payload b) east

theorem ready (east : Row) (b : Bool) : Ready (board east b) :=
  (launched ..).1

theorem only (east : Row) (b : Bool) (i : Int) :
    board east b i=if i=392 then b else board east false i := by
  have e : payload b=(0x219f70997a/4 ||| (b.toNat <<< 390)) := by
    cases b <;> decide
  by_cases g : i=392
  · rw [if_pos g,g]
    cases b <;> rfl
  rw [if_neg g]
  simp only [board,patch,e,install]
  split
  · rfl
  split
  · rfl
  split
  · rw [Nat.testBit_or,Nat.testBit_shiftLeft]
    change (_ || _)=(0x219f70997a/4 : Nat).testBit _
    by_cases k : (i-2).toNat≥390
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (show b.toNat<2^1 by cases b <;> decide)
        (Nat.pow_le_pow_right (by decide) (show 1≤(i-2).toNat-390 by omega)))]
      simp
    simp [k]
  rfl

private theorem packed {z : Nat} {y : Row} (h : Ready y) (p : Has y 2 34 z) :
    word y 0 36=2+4*(z%2^34) := by
  have q : word y 2 34=z%2^34 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases e : i<34
    · rw [Center.word_bit _ _ e,decide_eq_true e,Bool.true_and,p i e]
    rw [decide_eq_false e,Bool.false_and]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (short ..) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [word,word.eq_2,show (0+1:Int)=1 by decide,show (1+1:Int)=2 by decide,
    h.2.2.1,h.2.2.2,q]
  simp
  omega

set_option maxRecDepth 80000 in
theorem quiet (east : Row) : Hold.Safe (run (board east true) 1001) false := by
  have h := ready east true
  have r : Ready (run (board east true) 1001) := h.returning 91
  have p := throughRounds h (launched 1035 (payload true) east).2 91 34 (by decide)
  refine ⟨r,?_⟩
  rw [show Hold.width false=36 by rfl,packed r p]
  decide +kernel

set_option maxRecDepth 80000 in
theorem boundary (east : Row) :
    run (board east false) 847 2=false ∧ run (board east false) 858 2=true := by
  rw [board,show 847=11*77 by decide,show 858=11*78 by decide,
    sample _ _ _ _ (by decide),sample _ _ _ _ (by decide)]
  decide +kernel

/-- Exact absolute dates, in turns of eleven, after the settling interval. -/
theorem output (east : Row) (b : Bool) (n : Nat) (l : 7≤n) :
    run (board east b) (11*n) 2=(!b && decide (78≤n)) := by
  have h := ready east b
  cases b
  · have a := boundary east
    by_cases u : 78≤n
    · rw [decide_eq_true u]
      exact latch h (by decide : 7≤78) u a.2
    rw [decide_eq_false u]
    change _=false
    cases g : run (board east false) (11*n) 2
    · rfl
    have f := latch h l (show n≤77 by omega) g
    exact Bool.noConfusion (a.1.symm.trans f)
  change _=false
  have e := quiet east
  by_cases m : n≤91
  · cases g : run (board east true) (11*n) 2
    · rfl
    have f := latch h l m g
    rw [show 11*91=1001 by decide] at f
    exact Bool.noConfusion (e.result.1.symm.trans f)
  have q := (e.cycle (n-91)).result.1
  rw [←run_add,show 1001+11*(n-91)=11*n by omega] at q
  exact q

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Settle
