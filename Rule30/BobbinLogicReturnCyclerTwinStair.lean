import Rule30.BobbinLogicReturnCyclerTwinFold

/-! Twenty-five cells of an aligned active suffix can be removed
without affecting any of the six front-controller tests. Thus the
unbounded discrepancy between controllers is represented by a
single partial staircase of length at most 24. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act below rep)
open Drift (Sends)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 12000

def stair : Tape := rep [0,2,4,1,3] 5

theorem alignedStair : Gap true 4 stair 4 := by
  unfold stair
  iterate 25 apply Gap.cons
  exact .nil _

theorem afterStair (signal : Bool) (r : Digit) :
    Sends (endAt signal r) stair (endAt signal r) (ticks 0 625) := by
  have a : Sends (active r (first signal r)) (Five.store 25)
      (active r (first signal r)) (ticks 2 625) :=
    (Five.group r).thenRun (((both signal).thenRun (Calls.Tail.fixed 5)).thenRun
      (Five.scalar 625))
  let t := (enter true r (first signal r)).tail
  have i : active r (first signal r)=4::t := by
    have j := startEnter true r (first signal r)
    rw [show active r (first signal r)=enter true r (first signal r) from rfl,j]
    unfold t
    rw [j]
    rfl
  rw [Sends,i,act,below] at a
  have h : Sends t stair t (ticks 2 625) := ⟨(List.cons.inj a.1).2,a.2⟩
  have k : Sends [4] [2] [4] [0] := ⟨rfl,rfl⟩
  exact h.thenRun (Scale.copies k 625)

variable {f : Tape} {signal : Bool} {r s : Digit}

theorem extra (a : Legal s) : Round (f++stair) signal r s ↔ Round f signal r s := by
  have m := afterStair signal r
  have g : act (f++stair) (beginAt signal r)=endAt signal r ↔
      act f (beginAt signal r)=endAt signal r := by
    rw [Action.append]
    exact ⟨fun t => Stack.Countdown.cancel (t.trans m.1.symm),fun t => by rw [t,m.1]⟩
  unfold Round
  dsimp only
  rw [g]
  refine and_congr_right (fun h => ?_)
  rw [Action.below.product,h,m.2,alignedStair.trim]
  constructor
  · rintro ⟨i,j⟩
    have k := reflected i a
    exact ⟨k,(appendZeros a k 625).2.symm.trans j⟩
  · rintro ⟨i,j⟩
    obtain ⟨k,t⟩ := appendZeros a i 625
    exact ⟨k,t.trans j⟩

theorem sixExtra : Six (f++stair) signal ↔ Six f signal := by
  unfold Six
  exact forall_congr' fun _ => forall_congr' fun _ => extra (by unfold Legal;dsimp;omega)

theorem arbitrary (k : Nat) : Six (f++rep stair k) signal ↔ Six f signal := by
  induction k with
  | zero => rw [rep,List.append_nil]
  | succ k ih => rw [Action.rep.back,←List.append_assoc,sixExtra,ih]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
