import Rule30.WatchHeadCanalLatchEffect

/-! The stationary site 2 line loses one high exactly on the
positives. The subsequent fixed spatial report has the same truth
value as the raw observer and the actual sequence of Queue commands. -/
namespace Rule30.Cable.Latch
open Rotor.Front.Pair.Compass.Queue
open Flare
open Fast (shape)
open Column.Heartbeat (pulse lost breaks)
set_option maxRecDepth 4500

def deadline (n : Nat) := Oscillator.delay (T n)

variable (n : Nat) (a b : Bool)

theorem loss : (∃t,lost (start n a b) t) ↔ b=true := by
  rw [(calibrated n a b).event,(gated n a b).2]

theorem exactBreak (t : Nat) :
    breaks (start n a b) t ↔ t=deadline n ∧ b=true := by
  rw [(calibrated n a b).whenLost,(gated n a b).2];rfl

theorem result : Prefix.alarm.eventually (start n a b) ↔ b=true := by
  rw [Prefix.hears,(calibrated n a b).alarm,(gated n a b).2]

theorem sound : Prefix.alarm.eventually ((code n).row (raw a b)) ↔
    Halts CTS.next (target n).marked (CTS.initial (program n) (raw a b)) := by
  rw [encoded,result n a b,source]

theorem observer :
    let q := clock n a b
    Prefix.alarm.eventually q.x ↔ ∃i,q.RawReport (shape (program n)) 3 i 0 :=
  by
  dsimp only
  rw [actualRow]
  exact ((result n a b).trans (source n a b).symm).trans
    ((clock n a b).rawObserver (p:=target n) (w:=raw a b) (rawClock n a b) rfl)

theorem allTime :
    let x := start n a false
    Column.Heartbeat.intact x ∧
    (∀t,run x t 2=pulse t) ∧
    ∀p,0<p → (∀t,run x (t+p) 2=run x t 2) → 11≤p :=
  (calibrated n a false).stable (gated n a false).2

theorem positive :
    let x := start n a true
    (∀t<deadline n,run x t 2=pulse t) ∧ pulse (deadline n)=true ∧
    run x (deadline n) 2=false ∧ breaks x (deadline n) ∧ Flare.first x (deadline n+1) :=
  (calibrated n a true).missing (gated n a true).2

theorem quietUntil (t : Nat) (l : b=true → t≤deadline n) :
    ¬Prefix.alarm.fires (run (start n a b) t) := by
  cases b
  · exact fun e => Bool.false_ne_true ((result n a false).mp ⟨_,e⟩)
  rw [Prefix.fires]
  exact (positive n a).2.2.2.2.2 _ (by have := l rfl;omega)

theorem actual :
    let q := clock n a b
    (∃t,lost q.x t) ↔ ∃s : Bool,q.Mark (program n).size 3 (q.row (age n s)) := by
  dsimp only
  rw [actualRow]
  refine (loss n a b).trans ⟨fun g => ⟨a,(qualified n a b a).mpr ⟨rfl,g⟩⟩,?_⟩
  rintro ⟨s,g⟩
  exact ((qualified n a b s).mp g).2

def changed (t : Nat) :=
  if t<date n a then run (start n a true) t else run (interrupt n a true a) (t-date n a)

theorem prior (t : Nat) (h : t<date n a) : changed n a t=run (start n a true) t :=
  if_pos h

theorem after (t : Nat) : changed n a (date n a+t)=run (interrupt n a true a) t := by
  rw [changed,if_neg (by omega),Nat.add_sub_cancel_left]

theorem timely : date n a<Oscillator.delay (T n) := by
  cases a
  · rw [late];unfold Oscillator.delay T;omega
  rw [early];unfold Oscillator.delay T;omega

theorem restored (t : Nat) : changed n a t 2=pulse t := by
  by_cases h : t<date n a
  · rw [prior _ _ _ h]
    exact (calibrated n a true).unchanged _ (Nat.lt_trans h (timely n a))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [after]
  exact (silent n a).2.2 k

theorem vetoed (t : Nat) : ¬Prefix.alarm.fires (changed n a t) := by
  by_cases h : t<date n a
  · rw [prior _ _ _ h]
    exact quietUntil n a true _ (fun _ => Nat.le_of_lt (Nat.lt_trans h (timely n a)))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [after]
  exact fun g => (silent n a).1 ⟨_,g⟩

end Rule30.Cable.Latch
