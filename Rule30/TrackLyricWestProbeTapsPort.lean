import Rule30.TrackLyricWestProbeTapsDrive

/-! Actual console wires on a single visit. The stationary
receiver decides its two next dates by the finite sweeps. The
terminal branch never needs these two dates. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Shape (table)
open Stretch (high)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1550

def hand (b : Ferry.Chain) (f : Nat → Pair) (D t : Nat) : Pair :=
  let c := (Ferry.flow b f D (D+t) 0).core.now
  (c.echo .anchor,c.first.wave.1)
def survivor (b : Ferry.Chain) (f : Nat → Pair) (D t : Nat) :=
  (Ferry.flow b f D (D+t) 0).live
def cue (p : CTS.Program) (b : Ferry.Chain) (f : Nat → Pair) (D t : Nat) (last : Bool) :=
  pulse p (hand b f D) (survivor b f D) t last

variable {p : CTS.Program} {P w v : Word} {t k D s : Nat} {a : Bool}

theorem anchored (b : Ferry.Chain) (f : Nat → Pair) (p : CTS.Program) (N k : Nat) :
    final (pilot (hand b f (interval p N k))) (epoch p N k) := by
  intro t _
  rw [pilot,hand,(Ferry.listen ..).2]
  change port .anchor f (interval p N k) (interval p N k+t)=true ↔ _
  rw [interval,anchor,span]
  omega

theorem armed (b : Ferry.Chain) (f : Nat → Pair) (p : CTS.Program) (N k t : Nat) :
    stage (hand b f (interval p N k)) t=.active ↔ 4*epoch p N k≤t := by
  have h (D : Nat) : hand b f D=hands (Ferry.projectBank b) f D := by
    funext u;rw [hand,hands,Ferry.core]
  rw [h,interval,arm,span]

theorem arrived (b : Ferry.Chain) (o : opening p w k t) (i : 0<k) (l : large p w k) :
    let T := date p w k t
    let D := interval p w.length k
    final (survivor b (feed (trace p w) T D) D) (ageAt p w k t) := by
  dsimp only
  intro u z
  obtain ⟨a,_⟩ := Ferry.height o i l
  have r := recordAt (trace p w) (date p w k t) (duration p w.length k)
  change high (observed p w k t)=_ at r
  unfold ageAt at z ⊢
  rw [survivor,(Ferry.listen ..).1,Ferry.selected (by omega) r (by unfold lag;omega)]
  omega

theorem produced (b : Ferry.Chain) (o : opening (table P) w k t) (i : 0<k)
    (l : large (table P) w k) (e : line (table P) w k=a::v)
    (last : Bool) (u : Nat) :
    let p := table P
    let T := date p w k t
    let D := interval p w.length k
    cue p b (feed (trace p w) T D) D u last=true ↔
      T+u=target p w (k+1) (t+period p*Queue.cost p (3*k) a v) last :=
  timing o i l e (anchored b _ _ _ _) (arrived b o i l) (armed b _ _ _ _) last u

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
