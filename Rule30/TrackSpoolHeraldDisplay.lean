import Rule30.TrackSpoolHeraldAlarm
import Rule30.LampStopPlateStream

/-!
One physical run gives two displays, one raw decision bit and a
stationary alarm. The displays collect generated X letters from
spacetime, in order. They are not single contiguous tape rows.
-/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track LampStop TritLatch
set_option Elab.async false
set_option maxHeartbeats 1800000

def screen (P u : Word) (thin : Bool) :=
  Plate.display (board P u) P (count u.length) thin
def readout (P u : Word) := Switch.Command.unpack (screen P u false).tape
def decision (P u : Word) :=
  run (board P u) (Plate.readAt P (count u.length)) 445

theorem display {P : Word} (e : P.length%2=0) (u : Word) :
    screen P u false=Plate.substitution P (strip u) ∧
    screen P u true=Plate.thinning P (strip u) := by
  unfold screen board
  rw [←count_eq]
  exact ⟨Plate.first _ _ e,Plate.second _ _ e⟩

theorem result {P : Word} (e : P.length%2=0) (u : Word) :
    readout P u=written P u := by
  rw [readout,(display e u).1]
  exact Switch.Command.recover (written P u)

theorem light (P u : Word) : decision P u=true ↔ Plate.clear (strip u) := by
  rw [decision,←count_eq]
  exact Plate.trigger _ _

variable {α : Type} (a : Alphabet α) (c : Controller α)
  (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
  {w : List α} {u : Word}

include ne

theorem release (g : Ready c w) (f : Frames a c w u) (l : kind c w≠.halt) :
    Frames a c (Track.step c w) (readout (a.program c) u) := by
  rw [result (Switch.Command.lengthParity a c)]
  exact (launch a c ne g f).2.2.1 l

theorem classify (g : Ready c w) (f : Frames a c w u) :
    decision (a.program c) u=true ↔ kind c w=.halt :=
  (light _ _).trans (launch a c ne g f).2.1

theorem commandBoard (g : Ready c w) (f : Frames a c w u) :
    let P := a.program c
    let x := cfg P false u
    let i := Switch.Command.index u.length
    let T := alarmAt P u.length
    screen P u false=iterateSource CTS.next x (Code.elapsed x i) ∧
    screen P u true=iterateSource CTS.next x (Code.elapsed x (i+2)) ∧
    (decision P u=true ↔ kind c w=.halt) ∧
    (∀ t,pulse.fires (run (board P u) t) ↔ T≤t ∧ (t-T)%17=0 ∧ kind c w=.halt) ∧
    (kind c w≠.halt → Frames a c (Track.step c w) (readout P u)) := by
  have h := display (Switch.Command.lengthParity a c) u
  have e := epochs a c ne g f
  refine ⟨?_,?_,classify a c ne g f,ringsAt a c ne g f,release a c ne g f⟩
  · rw [Code.source];exact h.1.trans e.1.symm
  rw [Code.source];exact h.2.trans e.2.symm

end Rule30.TrackSpool.Herald
