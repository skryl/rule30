import Rule30.TrackLyricLook

/-! A one-cell path for the strict FIFO. Its west, and hence the
address table, is independent of every finite eastern payload. -/
namespace Rule30.TrackLyric.Watch
open Penta.Toll.East.StrikeGrid.Fifo
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 800000

def stock := Drain.install.row []
def atTick : Nat → Int := Look.site stock

theorem common (u : Word) : Look.Shared (Drain.install.row u) stock :=
  Look.common (Sweep.returns u) (fun j l => ((Drain.seed u).base j l).trans
    ((Drain.seed []).base j l).symm)

theorem address (t : Nat) : atTick t=Look.choose stock t := Look.lookup _ _

theorem periodic (t : Nat) : atTick (t+524288)=atTick t := Look.periodic _ _

theorem idle (u : Word) (t : Nat) (h : t%524288≠69556) :
    run (Drain.install.row u) t (atTick t)=false :=
  Look.idle (Sweep.returns []) (common u) t h

theorem pulse (u : Word) (t : Nat) :
    run (Drain.install.row u) t (atTick t)=true ↔
      ∃k,t=524288*k+69556 ∧ queue (Drain.install.row u) k=[] := by
  rw [atTick,Look.pulse _ stock (Sweep.returns []) (common u)]
  apply exists_congr
  intro k
  exact and_congr_right (fun e => e ▸ Drain.pin u k)

end Rule30.TrackLyric.Watch
