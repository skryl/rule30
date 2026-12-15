import Rule30.CompassSievePlan

/-!
A fixed absolute 01 distinguishes the two outcomes. The schedule
uses the bound and the second field only. Initial compensation also
uses the history of the actual payload. At the meeting tick the
entire half strictly to the left of the selected cell agrees, and
changing just that cell reverses the remaining decision.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sieve

open Abacus (Word)
open Ruler (frame)
open Watched (alarm)
open Watched.Control.Motion.Vault (Ray.Report)

def mask (n : Nat) := (choose n).mask
def k (n : Nat) := rank n (choose n)
def r (n : Nat) := q.tap (k n)
def tape (n a b : Nat) := input n (mask n) a b
def date (n b : Nat) := age n (choose n)-origin n (mask n) b b
def ticks (n b : Nat) := q.P*date n b
def site (n b : Nat) := Queue.Station.start (ticks n b)+↑(ticks n b)
def placed (n a b : Nat) := Queue.Station.splice table (tape n a b) (r n) (ticks n b)
def sample (n a b t : Nat) := run (placed n a b) (q.P*t) (Queue.Station.start (ticks n b)+↑(q.P*t))
def picked (n a b : Nat) := sample n a b (date n b)

theorem active (n : Nat) : 0<weight (mask n) := count _ _ (chosen n).1

theorem even (n b : Nat) : ticks n b%2=0 := by
  change Tally.period (Queue.data table).length*2^4*date n b%2=0
  rw [Nat.mul_right_comm,Nat.mul_mod]
  simp

theorem scheduled (n b : Nat) (e : b≤n) :
    origin n (mask n) b b+date n b=age n (choose n) := by
  apply Nat.add_sub_of_le
  apply Nat.le_trans (past _ _ _ _ e)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ 2))
    (Nat.le_add_right _ _)

theorem raw (n a b t : Nat) :
    sample n a b t=frame ((Queue.code table).row (tape n a b)) (q.P*t) (r n) := by
  have z := Queue.Station.retained table (tape n a b) _ (ticks n b) (q.P*t) _ (Int.le_refl (r n))
  rw [Int.sub_add_cancel] at z
  exact z

theorem value (n a b t : Nat) :
    sample n a b t=Queue.Degree.tap q (k n) (origin n (mask n) a b+t) := by
  rw [raw,Queue.encoded,Queue.install,Queue.Panel.deck]
  change frame (q.stream _) (q.P*_) _=_
  rw [q.offset]
  rfl

theorem captured (n a b : Nat) (e : b≤a) (l : a≤n) :
    picked n a b=decide (a=b) := by
  rw [picked,value]
  rcases Nat.eq_or_lt_of_le e with h|h
  · subst a
    rw [scheduled _ _ l,decide_eq_true (rfl : b=b)]
    exact (chosen n).2.1
  obtain ⟨d,y,z,f⟩ := shift _ _ _ (mask n) h l
  rw [f,Nat.add_right_comm,scheduled n b (by omega),decide_eq_false (by omega : a≠b)]
  exact (chosen n).2.2 d y z

theorem reports (n a b : Nat) (e : b≤a) (l : a≤n) :
    Ray.Report (placed n a b) (Queue.Station.due (ticks n b)) (decide (a=b)) := by
  rw [←captured _ _ _ e l,picked,raw]
  exact Queue.Station.signal _ _ _ _ (even _ _)

theorem detects (n a b : Nat) (e : b≤a) (l : a≤n) :
    alarm.eventually (placed n a b) ↔ Halts CTS.next CTS.halted (CTS.initial table (tape n a b)) := by
  rw [placed,Queue.Station.observed _ _ _ _ (even _ _)]
  change picked n a b=true ↔ Halts _ _ (installed n (mask n) a b)
  rw [captured _ _ _ e l,decide_eq_true_eq,sourceTest _ _ _ _ (active _) e l]

theorem neutral (n a a' b : Nat) (i : Int) (h : i<site n b) :
    run (placed n a b) (ticks n b) i=run (placed n a' b) (ticks n b) i :=
  Queue.Station.neutral _ _ _ _ h

theorem causal (n a b : Nat) :
    let x := run (placed n a b) (ticks n b)
    ∃ y : Row, (∀ i, y i=if i=site n b then !(x i) else x i) ∧
      (alarm.eventually y ↔ ¬alarm.eventually x) := by
  let z := Queue.Station.suffix table (tape n a b) (r n)
  exact ⟨_,Queue.Station.change (ticks n b) z,Queue.Station.causal _ z (even n b)⟩

end Rule30.Rotor.Front.Pair.Compass.Sieve
