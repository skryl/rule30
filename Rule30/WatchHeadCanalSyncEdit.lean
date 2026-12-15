import Rule30.WatchHeadCanalSyncLive

/-! A diagnostic anywhere along the right-moving data ray, even
during an earlier command, reverses the specified decision while
preserving the absence of premature alarms. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
open Compass.Pulse (Word)
open Edge (detector)

variable {w : Word} {j t : Nat}
def toggleAt (w : Word) (j t : Nat) := flip (run (board w) t) (↑t-↑(time w.length j))

theorem change (w : Word) (j t u : Nat) :
    Rightmost (run (toggleAt w j t) u) (run (board w) (t+u))
      (↑t-↑(time w.length j)+↑u) := by
  rw [run_add]
  apply Rightmost.after
  constructor
  · rw [toggleAt,flip,trial,if_pos rfl]
    cases run (board w) t (↑t-↑(time w.length j)) <;> decide
  intro i hi
  rw [toggleAt,flip,trial,if_neg (by omega)]

theorem during (h : Grid.ready w j) (l : j<w.length) (q : t≤time w.length j) :
    let x := toggleAt w j t
    let r := time w.length j-t
    (∀ i<r, ¬detector.fires (run x i)) ∧ (detector.fires (run x r) ↔ w[j]=false) := by
  intro x r
  constructor
  · intro i hi e
    rw [Edge.matchesAt] at e
    apply earlier h (t+i) (by unfold r at hi;omega)
    rw [Edge.matchesAt]
    intro k
    exact ((change w j t i).2 _ (by unfold r at hi;omega)).symm.trans (e k)
  have p := change w j t r
  rw [show t+r=time w.length j by unfold r;omega,
    show (↑t:Int)-↑(time w.length j)+↑r=0 by unfold r;omega] at p
  have k : ∀ i>0, run x r i=run field (time w.length j) i :=
    fun i hi => (p.2 _ hi).trans (openTail h _ hi)
  have e : run x r 0=(!run (board w) (time w.length j) 0) := Bool.eq_not_of_ne p.1
  rw [pattern k,e,sample h,List.getElem?_eq_getElem l]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
