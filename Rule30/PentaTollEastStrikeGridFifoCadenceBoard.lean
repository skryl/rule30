import Rule30.PentaTollEastStrikeGridFifoCadenceActive
import Rule30.TrackChimeCycleDetect

/-! The literal eight-appendant input and Cadence share a single
Rule 30 orbit. Both the moving reader and the stationary receiver
continue to work after any number of unrelated contacts. The former
still receives its past schedule and the finite input. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open TrackChime.Cycle (Board large)
open TrackTriplet (init rest)
open ForwardLoom.Spur
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 800

def payload (P w : Word) := (TrackOrigin.literal (Latch.table P)).data (TrackUniform.pack w)
def image (P w : Word) := (install gate 0 7).row (payload P w)

theorem literal (P w : Word) :
    payload P w=[true,false] ++ TrackUniform.pack w ++
      Rotor.Front.Pair.Compass.Queue.data (Latch.table P) ++ [true] :=
  TrackUniform.layout P w

theorem contents (P w : Word) (i : Int) (l : 8≤i) :
    image P w i=TrackUniform.row P w (i-8) := by
  rw [image,east fixed _ _ l,TrackUniform.row,Encoding.row]
  change _ = if i-8<0 then _ else
    let k := (i-8-0).toNat
    if h : k<(payload P w).length then (payload P w).get ⟨k,h⟩
    else Watched.code.right.read (k-(payload P w).length)
  rw [if_neg (by omega),Int.sub_zero]
  dsimp only
  split
  · rename_i h
    rw [List.getElem?_eq_getElem h];rfl
  rename_i h
  rw [List.getElem?_eq_none (by omega)]
  simp [Watched.code,Period.read]

def board (P w : Word) : Board P w where
  x := image P w
  R := 524288*7
  d := 8
  pulse := origin fixed (by decide) _
  short := Nat.le_trans (by decide) (large ..)
  width := by decide
  data := contents P w

theorem receiving (P w : Word) (cut : Nat) :
    (∃t,cut≤t ∧ Plate.alarm.fires (run (board P w).x t)) ↔
      ∃k,k%14=5 ∧ pickup (board P w).x k=true :=
  by
    dsimp only [board,image]
    exact selected (seed fixed (payload P w)) cut

variable {P w : Word} {H : Prop} (a : Board P w)

/-- The date is obtained from past raw head observations, with no
knowledge of the current unbounded tape provided to the reader. -/
def date (k : Nat) := TrackTriplet.first w+(a.schedule k).elapsed

theorem authentic (h : Latch.Emitter P w H) (k : Nat) :
    date a k=Queue.launch (3*k) (rest P w k) := by
  rw [date,a.follows h]
  exact (Walker.follows (Latch.table P) (init w) k (h.ongoing k)).1

/-- This is a finite moving-band equality test for the entire tape.
The width of the band can grow without bound. -/
theorem parsed (h : Latch.Emitter P w H) (i j : Nat) (v : Word) :
    a.device.parse (a.device.row (date a i)) j v=true ↔ j=3*i ∧ v=rest P w i := by
  apply a.device.parsed
  change 0+date a i=_
  rw [Nat.zero_add,authentic a h]

theorem coexist (h : Latch.Emitter P w H) (cut lag : Nat) :
    let z := board P w
    (∀i,z.bit i=(rest P w i).headD false) ∧
    (TrackChime.Trio.locked (z.received lag) ↔ H) ∧
    ((∃t,cut≤t ∧ Plate.alarm.fires (run z.x t)) ↔
      ∃k,k%14=5 ∧ pickup z.x k=true) := by
  exact ⟨fun i => ((board P w).read h i).trans (congrFun (TrackTriplet.valid h) i),
    (board P w).detect h lag,receiving P w cut⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence
