import Rule30.BobbinLogicQuotientInput
import Rule30.BobbinLogicBank

/-! The residue of a single count directly drives the next program
on the original five-rule queue. No phases are supplied in mid-run. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quotient
open Action (act below rep)
open Drift (Sends flat)
set_option Elab.async false

def dates (k : Nat) := stem k ++ [origin k]
def left (k : Nat) (z : Tape) := Reel.front (dates k) z
def right (k : Nat) (w : Tape) := Drift.convert (stem k) (flat (stem k).length) w
def load (k : Nat) (z w : Tape) (n : Nat) : State :=
  ⟨4,left k z ++ Scale.unary n ++ right k w⟩

def result (k n : Nat) (z w : Tape) :=
  pre (z ++ (output n).ones) (send (select k n) w)

theorem left_ok (k : Nat) (z : Tape) :
    Sends (flat (dates k).length) (left k z) (dates k) z := Reel.front_ok _ _

theorem right_ok (k : Nat) (w : Tape) :
    Sends (stem k) (right k w) (flat (stem k).length) w :=
  Drift.realizes _ _ _ (by rw [flat,List.length_replicate])

theorem length_dates (k : Nat) : (dates k).length=9*k+10 := by
  rw [dates,List.length_append,length_stem]; rfl

theorem arm (k n : Nat) (w : Tape) :
    Sends (dates k) (Scale.unary (5^k*n) ++ right k w)
      (flat (stem k).length ++ [(send (select k n) w).write])
      ((output n).ones ++ (send (select k n) w).ones) := by
  apply ((before k n).join (right_ok k w)).thenRun
  apply Sends.row
  rw [send.append,use];rfl

/-- For k=0 there is no divisibility promise. For k>0, k exact
divisions precede the last one. The installation accepts the original
number, with no quotient or remainder supplied by its user. -/
theorem run (k n : Nat) (z w : Tape) :
    turns (load k z w (5^k*n)) (9*k+10) = result k n z w := by
  have e := (left_ok k z).join (arm k n w)
  have a : 4::act (left k z ++ (Scale.unary (5^k*n) ++ right k w))
      (flat (dates k).length) =
      flat (dates k).length ++ [(send (select k n) w).write] := by
    rw [e.1,dates,List.length_append,List.length_singleton,flat,flat,List.replicate_succ]
    rfl
  have r := Scale.closes a
  rw [e.2,flat,List.length_replicate,length_dates] at r
  rw [load,List.append_assoc,r,result,pre,List.append_assoc]

theorem bound (k n : Nat) (z w : Tape) :
    (load k z w n).ones.length ≤
      120*((9*k+11)/2)^3 + 30*(z.length+w.length) + n := by
  have h := Drift.size (flat (dates k).length) (dates k) z (by rw [flat,List.length_replicate])
  have g := Drift.size (stem k) (flat (stem k).length) w (by rw [flat,List.length_replicate])
  change (left k z).length ≤ _ at h
  change (right k w).length ≤ _ at g
  rw [flat,List.length_replicate,length_dates,show 9*k+10+1=9*k+11 by omega] at h
  rw [length_stem] at g
  have a (x m : Nat) : Drift.price x*m ≤ 30*m := by
    rw [Drift.price];split <;> omega
  have b := Nat.pow_le_pow_left (show (9*k+9+1)/2 ≤ (9*k+11)/2 by omega) 3
  have c := a (9*k+10) z.length
  have d := a (9*k+9) w.length
  have f : (Scale.unary n).length=n := Reel.ticks_size 4 n
  change (left k z ++ Scale.unary n ++ right k w).length ≤ _
  rw [List.length_append,List.length_append,f]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Quotient
