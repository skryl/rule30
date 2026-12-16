import Rule30.CouplerFitBand

/-! Exact response on every initial tape. For this schedule the
response is completely determined by the initial age modulo 33. -/
namespace Rule30.Coupler.Corridor.Fit
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 420000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase
open Trail (rankAt)

variable (w : Word) (r : Nat)

theorem direct (i : Nat) :
    run (upper w r) (length (depth w r)) (pin (depth w r)+↑i)=
    view w r (duration w r) (q.tap (rankAt (index w)+1)+↑i) := by
  rw [←Terminal.retained _ (depth w r) _ _ (by unfold Terminal.ray;omega)]
  change run (row w r) _ _=_
  rw [view,(valid w r).2]
  congr 1
  unfold center Terminal.ray
  rw [(valid w r).2]
  omega

theorem guarded : Terminal.guarded (upper w r) (depth w r) := by
  have g := ((earliest w r).1).2.2
  have e := (q.blank _ _).mp g
  have u := Terminal.east q (rankAt (index w)) (by unfold rankAt Trail.date;omega)
  intro i l
  rw [show pin (depth w r)+1+↑i=pin (depth w r)+↑(i+1:Nat) by omega,direct]
  exact e.2 _ (by omega) (by omega)

theorem data : Terminal.data (upper w r) (depth w r)=
    decide (multiple (index w) (launch 0 w) r%2=1) := by
  have g := selectedBit w r
  rw [row,Terminal.retained _ _ _ _ (by unfold Terminal.ray;omega)] at g
  exact g

theorem residue (n e r : Nat) : multiple n e r%2=0 ↔ shift e%2=1 := by
  unfold multiple gate
  rw [show 30*n+107+10*r=(30*n+106+10*r)+1 by omega,Nat.pow_succ]
  omega

theorem localClock :
    Column.detects ((code r).row w) ↔ shift (launch 0 w)%2=1 := by
  rw [encoded,row,Terminal.decision (guarded w r) (valid ..).1,data,
    ←residue (index w) (launch 0 w) r,decide_eq_false_iff_not]
  omega

theorem same (v : Word) (s : Nat) (h : launch 0 w%33=launch 0 v%33) :
    Column.detects ((code r).row w) ↔ Column.detects ((code s).row v) := by
  rw [localClock,localClock]
  have k : shift (launch 0 w)=shift (launch 0 v) := by
    unfold shift
    rw [Nat.add_mod,Nat.mul_mod,h,←Nat.mul_mod,←Nat.add_mod]
  rw [k]

theorem first (h : shift (launch 0 w)%2=1) :
    Column.initialPair ((code r).row w) (605*depth w r+170) := by
  have g := Terminal.offered (guarded w r)
  have v := (localClock w r).mpr h
  rw [encoded,row,Terminal.decision (guarded w r) (valid ..).1] at v
  rw [v] at g
  rw [encoded,←Column.Heartbeat.pair_time (corridor w r).start.ready.armed]
  exact g.first (valid ..).1

theorem silent (h : shift (launch 0 w)%2≠1) :
    Column.Heartbeat.intact ((code r).row w) := by
  have z := fun a => h ((localClock w r).mp a)
  rw [encoded] at z ⊢
  rw [Column.Heartbeat.exact_clock (corridor w r).start.ready.armed,
    ←Column.equivalence (corridor w r).start.ready.armed]
  exact z

end Rule30.Coupler.Corridor.Fit
