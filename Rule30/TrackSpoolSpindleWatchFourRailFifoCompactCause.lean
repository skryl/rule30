import Rule30.TrackSpoolSpindleWatchFourRailFifoCompactSignal

/-!
An intervention is possible before the truth table, too. One
generated bit at tick 41 steers the sweep, the synthesized queue
bit and all future steps. All other sites at the edit tick agree.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact
open Ruler (frame)
set_option maxHeartbeats 800000
set_option maxRecDepth 6900

theorem altered {x : Row} {j : Int} {b : Bool} {c : Stage}
    (h : Mounted x j b c) (d : Bool) :
    Pair (frame (Watch.changed x j d) (c.ticks-41)) (j-↑c.width)
      (turn c.resident c.cycles) (c.signal d) := by
  obtain ⟨_,p,e⟩ := h.sender.switched d
  rw [Stage.sync] at p e
  have g := h.ready.input
  have f : HiddenTile.Strip (frame (Watch.changed x j d) (due c.cycles-41))
      (c.port j-34) 34 (armed (turn c.resident c.cycles)) := by
    intro i l
    rw [Watch.changed,e _ (by unfold Stage.port;omega)]
    exact g i l
  have l : c.ticks-41=due c.cycles-41+18 := by unfold Stage.ticks due Watch.time;omega
  rw [l,Ruler.add,←Stage.atPort]
  exact combined f p

theorem cause (c : Stage) (f : Truth) (n : Nat) (b d : Bool) :
    let x := board c f n b
    let y := Watch.changed x 0 d
    frame x 41 (-60)=b ∧ y (-60)=d ∧ (∀u,u≠-60 → y u=frame x 41 u) ∧
    ∀k, let z := frame y (atTime c n k-41)
        let j := atRay c n k
        Live z j n 0 (orbit (code (output c f d)) k) ∧
        (empty z j ↔ output c f d=false ∧ 2≤k) := by
  obtain ⟨h,_,r⟩ := boot c f n b
  obtain ⟨u,v,l,_,_,a⟩ := h.switched d
  refine ⟨u,v,l,?_⟩
  have s : StripPlan.Ring.Loaded (frame (Watch.changed (board c f n b) 0 d) (c.ticks-41))
      (origin c) (setup f n) 0 := by
    intro i
    rw [a _ (by unfold origin;omega),r]
  intro k
  have g := (write (altered h d) s).run k
  dsimp only
  have m : atTime c n k-41=c.ticks-41+15+duration n*k := by
    unfold atTime Stage.ticks Watch.time
    omega
  rw [m,Ruler.add,Ruler.add (Watch.changed _ _ _)]
  exact ⟨g,g.1.read.2.2.2.trans (silent _ _)⟩

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo.Compact
