import Rule30.ForwardLoomRecallPulse

namespace Rule30.ForwardLoom.Recall
open Seam

variable {a d k r j : Nat} (o : Open a d k r j)
include o

theorem due : date a d k r=startTime a d k+2*r := by
  rw [date,depth,delay,Probe.stop,show Probe.extra
    (awake (data a d true) k) (awake (data a d false) k) r=false from o.direct]
  rfl

theorem heartbeat {i : Nat} (e : startTime a d k=2*i) :
    (∀s,Seam.beat (board a d k r true) s=true) ∧
    Missing (board a d k r false) (i+r) := by
  have p (b : Bool) (s : Nat) (w : i≤s) :
      Seam.beat (board a d k r b) s=Seam.beat
      (Watched.Control.build (checkRail a d k r) (readKey a d k b)) (s-i) := by
    rw [Seam.beat,show 2*s+1=startTime a d k+(2*(s-i)+1) by omega,run_add,(held _ _ _ _ b).eq]
    rfl
  have t := (event (show test a d k r=true from o.valid)).2.1.2
  rw [due o] at t
  have h := checked o.valid
  refine ⟨fun s => ?_,⟨?_,fun s l => ?_⟩⟩
  · by_cases w : i≤s
    · rw [p _ _ w];exact always h o.direct _
    exact prelude _ _ _ _ _ _ (by omega)
  · rw [Seam.beat,show 2*(i+r)+1=startTime a d k+2*r+1 by omega]
    exact t
  · by_cases w : i≤s
    · rw [p _ _ w];exact preceding h o.direct _ (by omega)
    exact prelude _ _ _ _ _ _ (by omega)

theorem causal :
    let load := startTime a d k
    let X := board a d k r true
    let Y := board a d k r false
    firstGap Y (load+2*r) ∧ ¬doubleLow X ∧
    (∀s<load,¬gapAt X s ∧ ¬gapAt Y s) ∧
    firstGap (reverseAt (run X load) j) (2*r) ∧
      ¬doubleLow (reverseAt (run Y load) j) := by
  have t := event (show test a d k r=true from o.valid)
  rw [due o] at t
  exact ⟨t.2,t.1,fun _ h => ⟨(held _ _ _ _ _).safe _ h,(held _ _ _ _ _).safe _ h⟩,
    (stored o).2.2⟩

end Rule30.ForwardLoom.Recall
