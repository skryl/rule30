import Rule30.TrackSpoolHeraldPlate
import Rule30.LampStopPlateBoard

/-!
For a *single* ready compiler operation, an ordinary Rule 30 orbit
has an all-time fixed detector. The installed letters are a subsequence
of the incoming tape. Their addresses depend on its length, which
already distinguishes a stopping operation from a live one. This
theorem supplies no transport from one operation to the next.
-/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track LampStop TritLatch
set_option Elab.async false
set_option maxHeartbeats 1800000

def count (n : Nat) :=
  let h := (Switch.factor n).1
  (n+2^(h+2)-1-2^(h+1))/2^(h+2)
def board (P u : Word) := (Plate.code P).row (strip u)
def alarmAt (P : Word) (n : Nat) := Plate.date P (count n)

theorem count_eq (u : Word) : (strip u).length=count u.length :=
  pick_length _ _ _

theorem same (P u v : Word) (l : u.length=v.length) (j : Int)
    (h : j≤ -↑(216*Plate.width P (count u.length):Nat)) : board P u j=board P v j := by
  apply Plate.common _ _ _ _ j
  · rwa [count_eq]
  rw [count_eq,count_eq,l]

variable {α : Type} (a : Alphabet α) (c : Controller α)
  (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
  {w : List α} {u : Word}

include ne

theorem stops (g : Ready c w) (f : Frames a c w u) :
    pulse.eventually (board (a.program c) u) ↔ kind c w=.halt :=
  (Plate.detects _ _).trans (launch a c ne g f).2.1

theorem ringsAt (g : Ready c w) (f : Frames a c w u) (t : Nat) :
    let P := a.program c
    let T := alarmAt P u.length
    pulse.fires (run (board P u) t) ↔ T≤t ∧ (t-T)%17=0 ∧ kind c w=.halt := by
  dsimp only [board,alarmAt]
  rw [Plate.train,count_eq,(launch a c ne g f).2.1]

theorem oneShot (g : Ready c w) (f : Frames a c w u) :
    pulse.fires (run (board (a.program c) u) (alarmAt (a.program c) u.length)) ↔
      kind c w=.halt := by
  have z := ringsAt a c ne g f (alarmAt (a.program c) u.length)
  simpa using z

end Rule30.TrackSpool.Herald
