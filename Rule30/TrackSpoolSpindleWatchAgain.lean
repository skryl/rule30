import Rule30.TrackSpoolSpindleWatchPeriodic

/-!
A generated one-cell change can redirect every subsequent operation
of a repeated finite controller. Even the return to the first stage
uses the original stock.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open Ruler (frame)
set_option maxHeartbeats 5800000
set_option maxRecDepth 5500

variable {x : Row} {j : Int} {b : Bool} {c : Stage} {cs : List Stage}

theorem Loaded.switch (h : Loaded x j (c::cs)) (g : X x j b) (d : Bool) :
    let y := changed x j d
    let z := frame y (ticks (c::cs)-41)
    let u := j-↑(width (c::cs))
    frame x 41 (j-60)=b ∧ y (j-60)=d ∧ (∀i,i≠j-60 → y i=frame x 41 i) ∧
    X z u (applyAll d (c::cs)) ∧ Loaded z u (c::cs) := by
  have t := h.tape (by simp)
  have r := (installedBlock (c:=c) (ps:=cs.map block) t).mount g
  obtain ⟨a,f,p,_,u,v⟩ := r.switched d
  obtain ⟨z,q⟩ := beginBlock (c:=c) (ps:=cs.map block) t (Or.inl g)
  have w : Watch.tape (frame (changed x j d) (c.ticks-41)) (j-↑c.width) cs := by
    intro i l
    rw [v _ (by omega)]
    exact q i l
  have m := both (Or.inl u) (Or.inl z) w q v
  have e := h.next (by simp) g
  have l : 41≤c.ticks := by unfold Stage.ticks Stage.cycles time;omega
  have k : j-↑(width (c::cs))=j-↑c.width-↑(width cs) := by
    change j-↑(c.width+width cs:Nat)=_
    omega
  dsimp only
  refine ⟨a,f,p,?_⟩
  rw [k,ticks,show c.ticks+ticks cs-41=c.ticks-41+ticks cs by omega,Ruler.add,append]
  refine ⟨played u w,?_⟩
  rw [ticks,Ruler.add,k] at e
  intro i
  rw [m _ (by omega)]
  exact e i

theorem Loaded.cause (h : Loaded x j (c::cs)) (g : X x j b) (d : Bool) :
    let y := changed x j d
    let z := frame y (ticks (c::cs)-41)
    let u := j-↑(width (c::cs))
    frame x 41 (j-60)=b ∧ y (j-60)=d ∧ (∀i,i≠j-60 → y i=frame x 41 i) ∧
    ∀n, Walk (frame z (ticks (c::cs)*n)) (position u (c::cs) n)
      (valueAt (applyAll d (c::cs)) (c::cs) n) (c::cs) := by
  obtain ⟨a,f,p,u,v⟩ := h.switch g d
  refine ⟨a,f,p,?_⟩
  intro n
  obtain ⟨z,w⟩ := v.visit (by simp) u n
  exact walk z (w.tape (by simp))

end Rule30.TrackSpool.Spindle.Watch
