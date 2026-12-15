import Rule30.WatchHeadCanalSquareClock

/-! First loss, permanent rhythm on every deletion, and
equivalence of the two untimed detectors. -/
namespace Rule30.SparseTag.Square.Pivot
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (pulse lost breaks)
open Cable.Oscillator (pin)
set_option maxRecDepth 4500

open Cable.Duplex (valid)

variable (n : Nat)

theorem yes : valid (trials n (intact n))=true := by
  rw [same n _ (.inl rfl),accept]

theorem no (i : Nat) (z : Bool) (h : i<n) : valid (trials n (defect n i z))=false := by
  rw [same n _ (.inr ⟨i,h,z,rfl⟩),reject n i z h]

theorem differs (i : Nat) : missing n i≠intact n := by
  intro e
  have h := openLow n i
  rw [e,closedHigh n _ (.inl rfl)] at h
  cases h

theorem released : run (physical n (intact n)) (tempo n) (pin (tempo n))=true := by
  rw [output,high,yes];rfl

theorem positive :
    let x := physical n (intact n)
    (∀t<missTime n,run x t 2=pulse t) ∧ pulse (missTime n)=true ∧
    run x (missTime n) 2=false ∧ breaks x (missTime n) ∧
      Rotor.Front.Pair.Compass.Queue.Flare.first x (missTime n+1) :=
  (synced n _).missing (released n)

variable {w : Bits} (p : domain n w)
include p

theorem source : Reaches (CTS.initial program w) ↔ w=intact n := by
  rcases p with g|⟨k,l,rfl⟩
  · exact Square.source n g
  exact iff_of_false (never n k) (differs n k)

theorem steady (i : Nat) (a : Couple.Path target w i) :
    ¬CTS.halted (Focus.Path.state program w i) := by
  rcases p with g|⟨k,l,rfl⟩
  · exact Square.steady n g i a
  exact live n k _

theorem accepted :
    valid (trials n w)=true ↔ w=intact n ∨ w=missing n (selected n) := by
  constructor
  · intro g
    rcases p with (rfl|⟨k,l,b,rfl⟩)|⟨k,l,rfl⟩
    · exact .inl rfl
    · rw [no n k b l] at g
      cases g
    rw [(only n k l).mp g]
    exact .inr rfl
  rintro (rfl|rfl)
  · exact yes n
  exact selectedPass n

theorem decides : run (physical n w) (tempo n) (pin (tempo n))=true ↔ w=intact n := by
  constructor
  · intro e
    rw [output,Bool.and_eq_true,accepted n p] at e
    rcases e with ⟨e,a|rfl⟩
    · exact a
    rw [(low n).2] at e
    cases e
  rintro rfl
  exact released n

theorem allTime (e : w≠intact n) :
    let x := physical n w
    Column.Heartbeat.intact x ∧ (∀t,run x t 2=pulse t) ∧
    ∀a,0<a → (∀t,run x (t+a) 2=run x t 2) → 11≤a :=
  (synced n _).stable (Bool.eq_false_iff.mpr fun h => e ((decides n p).mp h))

theorem loss : (∃t,lost (physical n w) t) ↔ w=intact n := by
  rw [(synced n w).event,decides n p]

theorem exactBreak (t : Nat) : breaks (physical n w) t ↔ t=missTime n ∧ w=intact n := by
  rw [(synced n w).whenLost,decides n p];rfl

theorem result : Prefix.alarm.eventually (physical n w) ↔ w=intact n := by
  rw [Prefix.hears,(synced n w).alarm,decides n p]

theorem actualAlarm : Prefix.alarm.eventually (clock n w).x ↔ Reaches (CTS.initial program w) := by
  rw [actual,result n p,source n p]

theorem quiet (t : Nat) (h : t≤missTime n) : ¬Prefix.alarm.fires (run (physical n w) t) := by
  by_cases e : w=intact n
  · rw [e,Prefix.fires]
    exact (positive n).2.2.2.2.2 _ (by omega)
  exact fun g => e ((result n p).mp ⟨_,g⟩)

theorem trace : Tide.Beat.Trace Prefix.alarm w (clock n w) := by
  refine ⟨loaded ..,rfl,rfl,steady n p,?_,actualAlarm n p⟩
  intro t h
  rw [actual]
  rw [fitted n p] at h
  apply quiet n p
  have := room n
  unfold missTime Cable.Oscillator.delay
  omega

end Rule30.SparseTag.Square.Pivot
