import Rule30.WatchHeadCanalDualCode

/-! The stationary site 2 line loses one high exactly on the
positives. The subsequent fixed spatial report has the same truth
value as the raw observer and the actual sequence of Queue commands. -/
namespace Rule30.Cable.Dual
open Rotor.Front.Pair.Compass.Queue
open Flare
open Fast (shape)
open Column.Heartbeat (pulse lost breaks)
set_option maxRecDepth 4500

def deadline (n : Nat) := Oscillator.delay (T n)

variable (n : Nat) (a b : Bool)

theorem loss (h : Valid n a b) : (∃t,lost (start n a b) t) ↔ b=true := by
  rw [(calibrated n a b).event,(gated n a b h).2]

theorem exactBreak (h : Valid n a b) (t : Nat) :
    breaks (start n a b) t ↔ t=deadline n ∧ b=true := by
  rw [(calibrated n a b).whenLost,(gated n a b h).2];rfl

theorem result (h : Valid n a b) : Prefix.alarm.eventually (start n a b) ↔ b=true := by
  rw [Prefix.hears,(calibrated n a b).alarm,(gated n a b h).2]

theorem sound (h : Valid n a b) : Prefix.alarm.eventually (code.row (raw n a b)) ↔
    Halts CTS.next target.marked (CTS.initial program (raw n a b)) := by
  rw [encoded,result n a b h,source]

theorem observer (h : Valid n a b) :
    let q := clock n a b
    Prefix.alarm.eventually q.x ↔ ∃i,q.RawReport (shape program) 3 i 0 :=
  ((result n a b h).trans (source n a b).symm).trans
    ((clock n a b).rawObserver (p:=target) (w:=raw n a b) (rawClock n a b) rfl)

theorem allTime :
    let x := start n (negative n) false
    Column.Heartbeat.intact x ∧
    (∀t,run x t 2=pulse t) ∧
    ∀p,0<p → (∀t,run x (t+p) 2=run x t 2) → 11≤p :=
  (calibrated n (negative n) false).stable (gated n (negative n) false (Or.inr rfl)).2

theorem positive :
    let x := start n a true
    (∀t<deadline n,run x t 2=pulse t) ∧ pulse (deadline n)=true ∧
    run x (deadline n) 2=false ∧ breaks x (deadline n) ∧ Flare.first x (deadline n+1) :=
  (calibrated n a true).missing (gated n a true (Or.inl rfl)).2

theorem quiet (h : Valid n a b) (t : Nat) (l : b=true → t≤deadline n) :
    ¬Prefix.alarm.fires (run (start n a b) t) := by
  cases b
  · exact fun e => Bool.false_ne_true ((result n a false h).mp ⟨_,e⟩)
  rw [Prefix.fires]
  exact (positive n a).2.2.2.2.2 _ (by have := l rfl;omega)

theorem vetoed (t : Nat) : ¬Prefix.alarm.fires (changed n a t) := by
  by_cases h : t<date n a
  · rw [prior _ _ _ h]
    exact quiet n a true (Or.inl rfl) _ (fun _ => Nat.le_of_lt (Nat.lt_trans h (timely n a)))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [after]
  exact fun g => (silent n a).1 ⟨_,g⟩

theorem actual (h : Valid n a b) :
    let q := clock n a b
    (∃t,lost q.x t) ↔ ∃s : Bool,q.Mark program.size 3 (q.row (age n s)) := by
  refine (loss n a b h).trans ⟨fun g => ⟨a,(qualified n a b a).mpr ⟨rfl,g⟩⟩,?_⟩
  rintro ⟨s,g⟩
  exact ((qualified n a b s).mp g).2

end Rule30.Cable.Dual
