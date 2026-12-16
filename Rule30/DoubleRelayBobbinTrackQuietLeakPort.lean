import Rule30.DoubleRelayBobbinTrackQuietLeakBack
import Rule30.DoubleRelayBobbinTrackLatchStation

/-! Applying the date and initial-ray tests to physical outputs.
These are equivalences for the specified readers and prepared rows.
They do not apply to an arbitrary sender or to all input clocks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Leak
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open TrackBeacon (clock)
set_option Elab.async false

variable (p : CTS.Program) (w : Word) (r : Nat → Nat) (k n : Nat)

theorem actual :
    Aligned (Relay.put p w r k n) (Relay.date p w r k) (Relay.site p w r k n) k
      ((line p w k).headD false) := by
  refine ⟨⟨_,(Relay.finite p w r k n).2⟩,(Relay.station p w r k n).1,fun i g => ?_⟩
  rw [Relay.face]
  simp [show ¬i<Relay.site p w r k n by omega,show i≠Relay.site p w r k n by omega]

theorem initial_cell :
    let t := Relay.date p w r k
    let j := Relay.site p w r k n
    let x := Relay.put p w r k n
    (∀i>j-↑t,x i=model t j k i) ∧
    (Welcome.seen x ↔ (x (j-↑t) ^^ mask k t)=true) := by
  have h := preload (actual p w r k n)
  exact ⟨h.1,by rw [h.2];exact (Relay.station p w r k n).2.2.1⟩

theorem appointment (g : w.length≤k) :
    (Welcome.seen (Relay.put p w r k n) ↔ predict k (Relay.date p w r k)=true) ∧
    (Welcome.seen (Port.place p w r k n) ↔ predict k (Relay.date p w r k)=true) := by
  rw [(generated p w r k g).2]
  exact ⟨(Relay.station p w r k n).2.2.1,(Port.station w k n p r).2.1⟩

theorem output (g : w.length≤k) (l : 3≤k) (m : Nat) :
    let d := Relay.after k m
    Clash.Entry (run (Relay.put p w r k n) (Relay.date p w r k+d)) (Relay.site p w r k n+↑d) ↔
      predict k (Relay.date p w r k)=true := by
  rw [(generated p w r k g).2]
  exact (Relay.report p w r k n l m).2.2.2.1

theorem contrast {q : CTS.Program} {v : Word} {s : Nat → Nat}
    (a : Relay.date p w r k=Relay.date q v s k)
    (b : (line p w k).headD false≠(line q v k).headD false) (m : Nat) :
    Rightmost (run (Relay.put p w r k n) m) (run (Relay.put q v s k n) m)
      (Relay.entry (Relay.date p w r k) n+↑m) := by
  have h := actual q v s k n
  rw [Relay.site,←a] at h
  exact persistent (actual p w r k n) h b m

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Leak

namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Port
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Quiet.Leak (predict signal_date)
set_option Elab.async false
variable (P v : Word) (r : Nat → Nat) (k n : Nat)

theorem dates (g : (Weave.input v).length≤k) :
    Welcome.seen (plate P v r k n) ↔
      Alarm (fun j => predict j (Beam.time P v r j)) k := by
  rw [selected,Alarm,Alarm]
  have h (u : Nat) (l : k≤u) : read P v r u=predict u (Beam.time P v r u) :=
    signal_date (source P) (Weave.input v) r u (by omega)
  rw [h _ (by omega),h _ (by omega),h _ (by omega)]

end Rule30.DoubleRelay.Bobbin.Track.Latch.Port
