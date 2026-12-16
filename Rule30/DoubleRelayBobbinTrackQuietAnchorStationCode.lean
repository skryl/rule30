import Rule30.DoubleRelayBobbinTrackQuietAnchorStationLimit

/-! A finite patch on fixed exteriors for each selected visit.
The detector itself does not require the appointment as an input. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Station
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Watched (alarm)
open Watched.Control.Motion.Vault (Ray.walk)
open Rotor.Front.Pair.Compass.Queue.Station
set_option Elab.async false

open Watched.Control.Motion.Vault (Ray.Probe.encoded)
open Watched.Control (FeedRail.encoding)

def code (p : CTS.Program) (j r : Nat) : Encoding :=
  Watched.Control.FeedRail.encoding
    (fun w => (probe (atTick p w j r)).origin [])
    (fun w => (probe (atTick p w j r)).length [])
    (fun w => (probe (atTick p w j r)).control [] (data w (horizon p w j)))
    (fun w => data w (horizon p w j))

theorem installed (p : CTS.Program) (w : Word) (j r : Nat) :
    (code p j r).row w=put p w j r := by
  have z := Watched.Control.Motion.Vault.Ray.Probe.encoded
    (fun v => probe (atTick p v j r)) (fun _ => []) (fun v => data v (horizon p v j)) w rfl
  have h := (probe (atTick p w j r)).begins (a:=[]) (x:=data w (horizon p w j)) rfl
  exact z.trans h

theorem boundary (c : Weave.Table) (w : Word) (j r : Nat) :
    Watched.alarm.eventually ((code (Weave.program c) j r).row (Weave.input w)) ↔
      (Weave.state c (false,w) j).2=[] := by
  rw [installed,sees,exact_x,decide_eq_true_eq]

theorem flip_cell (c : Weave.Table) (w : Word) (j r : Nat) :
    Watched.alarm.eventually (edited (Weave.program c) (Weave.input w) j r) ↔
      (Weave.state c (false,w) j).2≠[] := by
  rw [causal,sees,exact_x,decide_eq_true_eq]

theorem same_visit (c : Weave.Table) (w : Word) (loss : Nat → Nat) (j : Nat) :
    let p := Weave.program c
    let u := Weave.input w
    let r := slot loss j
    let k := horizon p u j
    let t := atTick p u j r
    let y : Row := fun i => (code p j r).row u (i+shiftBy k t)
    Watched.alarm.eventually ((code p j r).row u) ↔ observe p u.length y loss j=true := by
  dsimp only
  rw [installed]
  exact verdict _ _ _ _

theorem family (c : Weave.Table) (w : Word) (r : Nat → Nat) :
    (∃j,Watched.alarm.eventually ((code (Weave.program c) j (r j)).row (Weave.input w))) ↔
      Weave.Stops c (false,w) := by
  simp only [boundary,Weave.terminal]

theorem script {n : Nat} (p : Script.Table n) (s : Script.State n) (r : Nat → Nat) :
    (∃j,Watched.alarm.eventually ((code Script.source j (r j)).row (Script.input p s))) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (family (machine Script.payload).compile (Script.word p s) r).trans (Script.fixed p s)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Station
