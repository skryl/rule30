import Rule30.GridRevisitPhaseForkWakeShieldWrite
import Rule30.LampStopBorrowToggleWriteCompare

/-!
A generated decision is used as the incoming borrow of an arbitrary
binary comparison. This composes a Hamming-distance test on two words
with a second comparison on two separate operands. Equality routes
the generated decision to the final fixed detector.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield.Compute
open Subtract.Delay.Hold
open Subtract.Delay.Hold.Epoch
open LampStop.Borrow.Toggle
open Write (Op)
open HiddenTile.Restart (Past)
open HiddenFollow.Pair (Bits)
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {x y : Row} {j i : Int} {p t u n m k s : Nat} {c : Bool}

variable {d : Bool} {v : List Op}

open Write.Arithmetic (check flag)

variable {a b w : Nat}
theorem compare (h : Fetch.Signal x j p (t+34*(8*k)) c)
    (d sub : Bool) (l : a<2^w) (u : b<2^w) (s : Nat) :
    Probe.detector.fires (run (load x j p t d (check sub w a b)) s) ↔
      s=report t w ∧ flag sub w a b (Station.bit k d) := by
  by_cases e : s<sample t 0
  · exact iff_of_false (waiting h e) (by unfold report sample;unfold sample at e;omega)
  have z := Write.Arithmetic.exact_time (running h d _) l u (s-sample t 0) (sub:=sub)
  rw [←run_add,Nat.add_sub_of_le (by omega : sample t 0≤s)] at z
  rw [z]
  exact and_congr (by unfold report sample;unfold sample at e;omega) Iff.rfl

theorem tie (a b : Nat) (s : Bool) : a<b+s.toNat ↔ a<b ∨ (a=b ∧ s=true) := by
  cases s <;> simp <;> omega

theorem route (h : Fetch.Signal x j p (t+34*(8*k)) c)
    (d : Bool) (l : a<2^w) (u : b<2^w) (s : Nat) :
    Probe.detector.fires (run (load x j p t d (check true w a b)) s) ↔
      s=report t w ∧ (a<b ∨ (a=b ∧ Station.bit k d=true)) := by
  rw [compare h d true l u,flag,if_pos rfl,tie]

theorem mismatch (A B : Bits) (c : Bool) (n : Nat) (l : a<2^w) (u : b<2^w) (s : Nat) :
    Probe.detector.fires (run (board A B c n 0 true (check true w a b)) s) ↔
      s=report (Distance.nominal n) w ∧
      (a<b ∨ (a=b ∧ 0<Distance.distance A B n)) := by
  rw [board,route (Distance.Alarm.signal A B c n 0 [] (fun _=>false)) _ l u,
    (Station.polarity _).1,decide_eq_true_eq,Distance.count]
  simp

theorem same (A B : Bits) (c : Bool) (n : Nat) (l : a<2^w) (u : b<2^w) (s : Nat) :
    Probe.detector.fires (run (board A B c n 0 false (check true w a b)) s) ↔
      s=report (Distance.nominal n) w ∧
      (a<b ∨ (a=b ∧ Distance.distance A B n=0)) := by
  rw [board,route (Distance.Alarm.signal A B c n 0 [] (fun _=>false)) _ l u,
    (Station.polarity _).2,decide_eq_true_eq,Distance.count]
  simp

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield.Compute
