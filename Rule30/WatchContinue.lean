import Rule30.WatchAligned

/-!
A switch straight into the autonomous 5,3 loop. The code provides
no probe pulse or time bound. These lemmas certify individual
first hits and visits to the permanently quiet set.
-/
namespace Rule30.Watched.Control

def hop (x : Nat) := act 3 (act 5 x)
abbrev after := iterateSource hop

def allows : Nat → Nat → Bool
  | 0,_ => true
  | n+1,x => !(x.testBit 0 || (act 5 x).testBit 0) && allows n (hop x)

theorem allowed (n x : Nat) (h : allows n x=true) :
    Gap (launch [] x) (10*n) (launch [] (after x n)) := by
  induction n generalizing x with
  | zero => exact Gap.refl _
  | succ n ih =>
    simp only [allows,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff] at h
    rw [Nat.mul_succ,Nat.add_comm]
    exact ((jump [] _ h.1.1).trans (jump [3] _ h.1.2)).trans (ih _ h.2)

theorem reports (n x : Nat) (h : allows n x=true)
    (e : (after x n).testBit 0=true) : First (launch [] x) (10*n) :=
  (allowed n x h).report ((gate _ _).mpr e)

theorem reports_later (n x : Nat) (h : allows n x=true)
    (e : (after x n).testBit 0=false) (v : (act 5 (after x n)).testBit 0=true) :
    First (launch [] x) (10*n+6) :=
  ((allowed n x h).trans (jump [] _ e)).report ((gate _ _).mpr v)

theorem stable (n x : Nat) (h : allows n x=true) (e : Stable (after x n)) :
    ¬ alarm.eventually (launch [] x) := mt (allowed n x h).eventual.mp e.silent

end Rule30.Watched.Control
