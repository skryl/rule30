import Rule30.DoubleRelayBobbinTrackSoloFenceAlarm
import Rule30.DoubleRelayBobbinTrackPostReaderPulse

/-! Stationary three-low detection on every CM2 program. A dedicated infinite
western installation prepares the guards. The eastern input is unchanged. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Pulse
open Post.Reader
open Post.Reader.Jobs (service accepts payload)
open ForwardLoom.Spur (heads)
set_option Elab.async false
set_option maxHeartbeats 1800000

variable (a : Jobs.Job)

def unit (start : Nat) : Job where
  source := service.source
  payload := service.payload a
  live := service.ongoing a
  east := service.east a
  period := service.period a
  dyadic j := by
    change (2 ^ exponent service.source (service.payload a) * 2 ^ j) % 31 ≠ 0
    rw [←Nat.pow_add]
    exact dyadic _
  header := service.returns a
  start := start
  rank := service.rank
  high := service.high

def seed := (unit a 0).row

theorem literal (i : Int) (h : 11<i) :
    seed a i=east Penta.Pulse.source (payload a) 38 i :=
  ((unit a 0).preserved i (by change 11-(↑(0:Nat):Int)<i; omega)).symm

theorem delayed (s cut : Nat) :
    (∃ t, s≤t ∧ cut≤t ∧ alarm (unit a s).row t) ↔ Two.CM.Terminates a.1 a.2 :=
  (unit a s).cofinal (accepts a) (Jobs.reports a) (Jobs.permanent a) cut

theorem fixed (cut : Nat) :
    (∃ t≥cut, alarm (seed a) t) ↔ Two.CM.Terminates a.1 a.2 := by
  simpa only [seed,Nat.zero_le,true_and] using delayed a 0 cut

theorem raw (cut : Nat) :
    (∃ t≥cut, run (seed a) t 11=false ∧ run (seed a) (t+1) 11=false ∧
      run (seed a) (t+2) 11=false) ↔ Two.CM.Terminates a.1 a.2 :=
  fixed a cut

theorem origin (t : Nat) :
    alarm (seed a) t ↔ ∃ n, t+1=(unit a 0).receipt n ∧
      (HiddenTile.Ivy.Fifo.line Penta.Pulse.source (payload a)
        (Penta.Pulse.tick ((unit a 0).index n))).head?=some true := by
  rw [seed,(unit a 0).exact (by exact Nat.zero_le _)]
  exact exists_congr (fun n => and_congr_right fun _ => Jobs.meaning a _)

theorem gate (n : Nat) (b : Bool) :
    let u := unit a 0
    alarm (Wire.set (run (seed a) (u.tick n)) (11+↑(u.hops n)) b)
      (u.hops n-1) ↔ b=true :=
  (unit a 0).toggle n b

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Pulse
