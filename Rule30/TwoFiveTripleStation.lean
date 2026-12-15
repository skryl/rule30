import Rule30.TwoFiveTripleScan
import Rule30.TwoFiveStation

/-!
Any width of at least two bits, one fixed detector and three choices
of entry packet. The terminal packet distinguishes all four possible
counts of successful debits when three are requested.
-/
namespace Rule30.Two.Feedback.Five.Triple
open Recurrent Control
open PairLatch (value terminal exact_borrow)
open Tandem (take subtract)
set_option Elab.async false

def startB (k : Stage) := decide (k=2)
def startC (k : Stage) := decide (k≠0)
def start (k : Stage) := label 0 (startB k) (startC k) true

theorem initial (k : Stage) : Legal 0 (startB k) (startC k) true=true :=
  by decide +revert +kernel

def code (x : Nat) : State := if x=0 then 4 else if x=1 then 2 else if x=2 then 0 else 1
def count (s : State) : Nat := if s=4 then 0 else if s=2 then 1 else if s=0 then 2 else 3

theorem counted (x : Nat) : count (code x)=min x 3 := by
  unfold code count
  by_cases z : x=0
  · rw [z];rfl
  by_cases a : x=1
  · rw [a];rfl
  by_cases b : x=2
  · rw [b];rfl
  rw [if_neg z,if_neg a,if_neg b,Nat.min_eq_right (by omega)]
  rfl

theorem wide (w : List Bool) (a : 2≤w.length) : 3<2^w.length :=
  Nat.lt_of_lt_of_le (show 3<2^2 by decide) (Nat.pow_le_pow_right (by decide) a)

theorem empty_middle (w : List Bool) (b c : Bool) (a : 2≤w.length) :
    value (middle w b c)=0 ↔ value w=b.toNat+c.toNat := by
  rw [middle,Tandem.zero_first _ _ (by rw [Tandem.length];omega)]
  have e := Tandem.balance w b
  have g := wide w a
  rw [exact_borrow] at e
  cases b <;> cases c <;> by_cases h : value w=0 <;> simp [h] at e ⊢ <;> omega

theorem completed (n : Nat) (w : List Bool) (a : w.length=n+2) (k : Stage) :
    (serial 0 w).action (start k)=
      if k=2 ∧ value w=0 then 4
      else if k≠0 ∧ value w=(startB k).toNat then 2
      else if value w=k.val then 0 else 1 := by
  have m : (startB k).toNat+(startC k).toNat=k.val := by
    have z : ∀ i : Stage, (startB i).toNat+(startC i).toNat=i.val := by decide +kernel
    exact z k
  rw [start,(result_all _ _ _ _ _ (initial k)).2,a,(time n).1,
    exact_borrow,exact_borrow,exact_borrow]
  simp only [label,Bool.and_eq_true,Bool.true_and,decide_eq_true_eq,
    Tandem.zero_first _ _ (show 0<w.length by omega),empty_middle w _ _ (by omega),m]
  simp [startB,startC]

theorem output (w : List Bool) (a : 2≤w.length) :
    (serial 0 w).action (start 2)=code (value w) := by
  rw [completed (w.length-2) w (by omega)]
  simp [code,startB]

theorem compare (w : List Bool) (a : 2≤w.length) (k : Stage) :
    (serial 0 w).action (start k)=0 ↔ value w=k.val := by
  rw [completed (w.length-2) w (by omega)]
  have z : ∀ k : Stage, k=0 ∨ k=1 ∨ k=2 := by decide +kernel
  rcases z k with rfl|rfl|rfl <;> simp [startB]
  all_goals split <;> try simp
  all_goals first | omega | split <;> try simp
  all_goals first | omega | split <;> try simp
  all_goals omega

theorem live (w : List Bool) (k : Stage) :
    let d := serial 0 w
    Active (d.seed d.delay (start k)) (Seal.tape (Recurrent.Line.clock d.delay Wall.stripe))
      0 w (startB k) (startC k) true :=
  ⟨initial k,Device.start _ _ _⟩

theorem date (w : List Bool) (a : 2≤w.length) :
    (serial 0 w).date=13*(2049*(7*w.length+120))+4 := by
  unfold Device.date Device.delay Device.turns
  rw [duration_all]
  have e := (time (w.length-2)).2
  rw [show w.length-2+2=w.length by omega] at e
  omega

theorem pulse (w : List Bool) (a : 2≤w.length) (k : Stage) (t : Nat) :
    detector.fires (run ((serial 0 w).board (start k)) t) ↔
      t=13*(2049*(7*w.length+120))+4 ∧ value w=k.val := by
  rw [Device.pulse,date w a,compare w a]

end Rule30.Two.Feedback.Five.Triple
