import Rule30.PentaTollEastStrikeGridFifoCadenceReplay

/-! Endpoints for the calibrated simultaneous pair. The local wire
conditions refer to real, unedited cells before the first pickup.
Accepting all internally consistent restarts is ruled out even if
the listener checks the entire tail of the candidate execution. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Quarter
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open TrackChime.Cycle (Board)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 950

variable {P w : Word} {H : Prop} (a : Board P w)

structure Link : Prop where
  clean : ∀k,k%14=5 → Probe.waiting a k → pickup a.x k=true →
    ∃i,slot a i≤k ∧ high a i
  send : ∀j,∃n,let i := j+40*n
    Probe.waiting a (slot a i) → high a i → pickup a.x (slot a i)=true

def heard := ∃k,k%14=5 ∧ pickup a.x k=true

theorem justified (h : Latch.Emitter P w H) (l : Link a) (e : heard a) : H := by
  obtain ⟨k,g,b⟩ := e
  obtain ⟨j,_,v,f,r⟩ := Probe.first a k g b
  obtain ⟨_,_,q⟩ := l.clean j v f r
  exact sound a h q

theorem bridge (h : Latch.Emitter P w H) (l : Link a) : heard a ↔ H := by
  refine ⟨justified a h l,?_⟩
  intro y
  obtain ⟨j,f⟩ := h.stable y
  obtain ⟨n,e⟩ := l.send j
  apply Classical.byContradiction
  intro z
  have b : Probe.waiting a (slot a (j+40*n)) :=
    fun i _ v => Bool.eq_false_iff.mpr (fun d => z ⟨i,v,d⟩)
  exact z ⟨_,armed a _,e b ((terminal a h _).mpr (f n).1)⟩

/-- A test that accepts a complete local transcript from an arbitrary
late reset. The start phase and every subsequent parser, movement and
two-high decision must be correct, forever. -/
def freeStart (cut : Nat) := ∃o, o%8=0 ∧ ∀j,
  cut<a.device.P*Replay.date P [false] o j ∧
  (∃u, a.device.parse (a.device.row (Replay.date P [false] o j)) (3*(o+j))
        (Replay.bit a [false] o j 1::u)=true ∧
    Replay.date P [false] o j+
      Queue.cost (Latch.table P) (3*(o+j)) (Replay.bit a [false] o j 1) u=
      Replay.date P [false] o (j+1)) ∧
  (Replay.high a [false] o j ↔ j%40=0)

theorem falseStart (h : Latch.Emitter P w H) (n : ¬H) (cut : Nat) :
    freeStart a cut ∧ (∀i,¬high a i) ∧ ¬(Link a ∧ heard a) :=
  ⟨Replay.unanchored a cut,fun _ b => n (sound a h b),
    fun e => n (justified a h e.1 e.2)⟩

theorem stationary (h : Latch.Emitter P w H) (l : Link (board P w)) (cut : Nat) :
    (∃t,cut≤t ∧ Plate.alarm.fires (run (board P w).x t)) ↔ H :=
  (receiving P w cut).trans (bridge _ h l)

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem raw (cut : Nat) :
    (∃i,cut≤i ∧ high (Probe.fixedBoard p s) i) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  detection (Probe.fixedBoard p s) (Latch.Fixed.correct p s) cut

theorem fixed (l : Link (Probe.fixedBoard p s)) (cut : Nat) :
    (∃t,cut≤t ∧ Plate.alarm.fires (run (Probe.fixedBoard p s).x t)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  stationary (Latch.Fixed.correct p s) l cut

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Quarter
