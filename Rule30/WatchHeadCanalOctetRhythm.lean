import Rule30.WatchHeadCanalOctetClock

/-! First loss, permanent rhythm on every deletion, and
equivalence of the two untimed detectors. -/
namespace Rule30.SparseTag.Octet
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (pulse lost breaks)
open Cable.Oscillator (pin)
set_option maxRecDepth 4500

variable (n i : Nat) (z : Bool)

theorem released : run (physical n (intact n)) (tempo n) (pin (tempo n))=true := by
  rw [output,high,accept];rfl

theorem caught (h : i<n) :
    run (physical n (defect n i z)) (tempo n) (pin (tempo n))=false := by
  rw [output,reject n i z h,Bool.and_false]

theorem allTime (h : i<n) :
    let x := physical n (defect n i z)
    Column.Heartbeat.intact x ∧ (∀t,run x t 2=pulse t) ∧
    ∀p,0<p → (∀t,run x (t+p) 2=run x t 2) → 11≤p :=
  (synced n _).stable (caught n i z h)

theorem positive :
    let x := physical n (intact n)
    (∀t<missTime n,run x t 2=pulse t) ∧ pulse (missTime n)=true ∧
    run x (missTime n) 2=false ∧ breaks x (missTime n) ∧
      Rotor.Front.Pair.Compass.Queue.Flare.first x (missTime n+1) :=
  (synced n _).missing (released n)

variable {w : Bits} (p : promised n w)
include p

theorem decides : run (physical n w) (tempo n) (pin (tempo n))=true ↔ w=intact n := by
  rcases p with rfl|⟨k,l,b,rfl⟩
  · exact iff_of_true (released n) rfl
  exact iff_of_false (fun e => Bool.false_ne_true ((caught n k b l).symm.trans e))
    (distinct n k b l)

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
  rw [formed n p] at h
  apply quiet n p
  have := room n
  unfold missTime Cable.Oscillator.delay
  omega

end Rule30.SparseTag.Octet
