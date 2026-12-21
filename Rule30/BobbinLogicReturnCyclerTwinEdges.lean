import Rule30.BobbinLogicReturnCyclerTwinLower

/-! Two short partial staircases engage the full multiplier. Seven
cells to the left on digit 2 or three cells to the right of digit 1
would create at least 625 extra zeros. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act below rep)
open Drift (Sends)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 2000000

def edgeIn : Tape :=
  [2,0,3,3,1,0,1,1,4,4,1,4,4,4,4,4,1,2,4,4,4,4,4,4,4,4,1,3,1,4,4,4,4,4,4,4,4,4,1,3]
def edgeOut : Tape :=
  [2,0,4,3,1,1,1,1,4,4,1,0,0,4,4,4,1,3,4,4,4,4,4,4,4,4,1,1,1,4,4,4,4,4,4,4,4,3,3,2]

theorem edgeLeft : Sends edgeIn (ending 4 7) (Five.base 2).tail [2] := by
  apply Reel.sound
  decide +kernel

theorem edgeRight : Sends (Five.base 1).tail [0,2,4,1] edgeOut [2] := by
  apply Reel.sound
  decide +kernel

def gain (signal : Bool) (r : Digit) := update (first signal r)++[4]

theorem multiply (signal : Bool) (r : Digit) :
    Sends (gain signal r) [2] (gain signal r) (ticks 0 625) := by
  have c : Sends [4] [2] [4] [0] := ⟨rfl,rfl⟩
  exact (((both signal).thenRun (Calls.Tail.fixed 5)).thenRun (Five.scalar 625)).thenRun
    (Scale.copies c 625)

theorem splitEnd (signal : Bool) (r : Digit) :
    endAt signal r=(Five.base r).tail++gain signal r := by
  have h := (Five.headers r).2.2.1
  change (Five.base r++update (first signal r)).tail++[4]=_
  conv => lhs; rw [h]
  conv => rhs; rw [h]
  simp only [List.cons_append,List.tail_cons,List.append_assoc,gain]

variable {c v : Control} {signal : Bool}

theorem extraUnit (c : Control) : back c 1=0::Normal.move 2 (back c) := by
  rw [back,send.append]
  change 0::Branch.sec (c.mid++c.last) (2+4)=_
  rw [Normal.add]
  rfl

theorem leftLimit (h : Check true (first signal 2) 2 c v) (g : endpoint v=4)
    (k : measure false v≤48) : trail true 4 (profile c)≤6 := by
  apply Nat.le_of_not_gt
  intro a
  obtain ⟨w,t⟩ := endBound (by omega : 7≤trail true 4 (profile c))
  have z : act (profile c) (beginAt signal 2)=endAt signal 2 :=
    (pushCut h (show 0<625 by decide) g).1
  have p : Sends (edgeIn++gain signal 2) (ending 4 7) (endAt signal 2) (ticks 0 625) :=
    by rw [splitEnd];exact edgeLeft.thenRun (multiply signal 2)
  have b := forceTail z t p (zeroGap _)
  rw [tickLength] at b
  have m := rangePush h (by decide) (show 0<625 by decide) g
  change span false 4 (below (profile c) (beginAt signal 2)) (below (back c 2)
    (endAt signal 2))=measure false v+51 at m
  unfold span at m
  omega

theorem rightLimit (h : Check true (first signal 1) 1 c v) (g : endpoint v=4)
    (k : measure false v≤48) : lead true 4 (back c)≤2 := by
  apply Nat.le_of_not_gt
  intro a
  obtain ⟨w,t⟩ := beginBound (by omega : 3≤lead true 4 (back c))
  have j : back c 1=[0,2,4,1]++Normal.move 2 w := by
    rw [extraUnit,t,Normal.move,List.map_append]
    rfl
  have p : Sends (endAt signal 1) [0,2,4,1] (edgeOut++gain signal 1) (ticks 0 625) :=
    by rw [splitEnd];exact edgeRight.thenRun (multiply signal 1)
  have b := forceFront j p (zeroGap _)
  rw [tickLength] at b
  have m := rangePush h (by decide) (show 0<625 by decide) g
  change span false 4 (below (profile c) (beginAt signal 1)) (below (back c 1)
    (endAt signal 1))=measure false v+26 at m
  unfold span at m
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
