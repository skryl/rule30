import Rule30.CompassBellApertureSevenSoundPortRivetLedgerSeed

/-! The promise excludes arrivals earlier than the comparison.
On equality the pulse withdraws the sampled high. On a strict
surplus the guide supplies it. Either decision is permanent. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger
open Rule30.HiddenTile Rule30.HiddenTile.Pace
open Ruler (frame)

variable {n k : Nat} {w : Data}

theorem edge (n k : Nat) (w : Data) (t : Nat) (l : t<due w.length (w.count true)) :
    Edge (frame (seed n k w) t) (origin n w.length k) t := by
  have a := readout (installed n k w) t l
  rwa [launch,Int.add_sub_cancel] at a

theorem prepared (n : Nat) (l : k≤w.count true) :
    Pin.Prepared (seed n k w) (due w.length k) n :=
  slot (shared n k w) (fun t a=>edge _ _ _ _ (by unfold due at *;omega))

theorem deliver (n : Nat) (l : k≤w.count true) :
    run (seed n k w) (due w.length k) (Pin.site (due w.length k) n)=decide (k<w.count true) := by
  have a := bit (installed n k w) k l
  rwa [launch,Int.add_sub_cancel,frame,origin,Int.sub_add_cancel] at a

theorem verdict (n : Nat) (l : k≤w.count true) :
    Pin.Verdict (run (seed n k w)) (due w.length k) n (decide (k<w.count true)) := by
  have h := (prepared n l).result.1
  rwa [deliver n l] at h

theorem signals (n : Nat) (l : k≤w.count true) :
    (Sound.alarmBit.eventually (seed n k w) ↔ k<w.count true) ∧
    ((∃i,Meter.Thirteen.alarm (run (seed n k w)) i) ↔ k<w.count true) := by
  have h := (prepared n l).result.2
  rwa [deliver n l,decide_eq_true_eq] at h

theorem reverse (n : Nat) (l : k≤w.count true) :
    let t:=due w.length k
    Pin.Verdict (Pin.change (seed n k w) (Pin.site t n) t) t n (!decide (k<w.count true)) := by
  have h := (prepared n l).reverse
  rw [deliver n l] at h
  exact h

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
