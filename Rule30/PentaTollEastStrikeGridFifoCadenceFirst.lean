import Rule30.PentaTollEastStrikeGridFifoCadenceStartup

/-! The first eligible pickup is a three-case finite test shared
by all machine tables, program counters and register values. The
reference controls contain exactly the four displayed highs. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Startup
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (Z)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1300

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem address : Track.Latch.port Track.Latch.Fixed.alphabet false=672987 := by
  rw [Track.Latch.port,Track.Latch.Fixed.alphabet,(Weave.Counter.Small.full _).1,Universal.size_eq]
  rfl

def pad := TrackUniform.pad (Track.Latch.Fixed.word p s)

theorem choices : allowed (pad p s) :=
  padding Track.Latch.Fixed.alphabet Track.Latch.Fixed.controller
    TrackLyric.Sender.magnitude (Track.Latch.Fixed.cells p s)

theorem represented : banner (pad p s) <+: payload Track.Latch.Fixed.P (Track.Latch.Fixed.word p s) :=
  mountedBanner _ _ (fixedHead Track.Latch.Fixed.alphabet Track.Latch.Fixed.controller
    TrackLyric.Sender.magnitude address (Track.Latch.Fixed.cells p s))

theorem common (k : Nat) (l : k≤23) :
    pickup (Probe.fixedBoard p s).x k=pickup (control (pad p s)) k :=
  pickupAt _ _ _ (represented p s) k l

theorem firstPulse (d : Nat) (e : pickup (control d) 5=true) (f : pad p s=d) :
    Plate.alarm.fires (run (Probe.fixedBoard p s).x 3739553) := by
  have y := common p s 5 (by decide)
  rw [f,e] at y
  have z : initial gate (Probe.fixedBoard p s).x := by
    dsimp only [Probe.fixedBoard,board,image];exact seed fixed _
  apply (Cadence.exact z 3739553).mpr
  refine ⟨3,rfl,2,by decide,?_⟩
  change Admission.apply (gate 5) (pickup (Probe.fixedBoard p s).x 5)=true
  rw [y];rfl

theorem before (d : Nat) (e : pickup (control d) 5=false) (f : pad p s=d)
    (t : Nat) (l : t<11079585) :
    ¬Plate.alarm.fires (run (Probe.fixedBoard p s).x t) := by
  have y := common p s 5 (by decide)
  rw [f,e] at y
  have z : initial gate (Probe.fixedBoard p s).x := by
    dsimp only [Probe.fixedBoard,board,image];exact seed fixed _
  intro v
  obtain ⟨j,b,i,r,h⟩ := (Cadence.exact z t).mp v
  rw [hit,gate] at h
  split at h
  · rw [show 2*i+1=5 by omega,y] at h
    exact Bool.false_ne_true h
  have off : ∀b,Admission.apply Admission.off b≠true := by decide
  exact off _ h

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Startup
