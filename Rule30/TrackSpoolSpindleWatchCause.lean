import Rule30.TrackSpoolSpindleWatchBoard

/-!
One changed cell in the generated Z record steers the arriving
pulse. The waiting letter and all the following stock are unchanged.
The terminal X uses the new pulse and the original resident value.
-/
namespace Rule30.TrackSpool.Spindle.Watch
open Thread (Register edit cut)
open Ruler (frame)
open HiddenTile (Strip)
open HiddenTile.Ivy.Fifo (Word)
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800

variable {x y : Row} {j : Int} {a b d : Bool} {c : Stage}

theorem sameWest (h : ∀r,r<j → x r=y r) (g : Strip x (j-34) 34 (armed a))
    (p : Register x j b) (q : Register y j d) :
    ∀i,i<j-34 → frame x 18 i=frame y 18 i := by
  have f : Strip y (j-34) 34 (armed a) := by
    intro i l
    rw [←h _ (by omega)]
    exact g i l
  have u (t : Nat) (z : t≤18) : ∀i,i<j-34 → frame x t i=frame y t i := by
    induction t with
    | zero =>
      intro i l
      rw [Ruler.origin,Ruler.origin,h _ (by omega)]
    | succ t ih =>
      have s (r : Int) (l : r<j-32) : frame x t r=frame y t r := by
        by_cases e : r<j-34
        · exact ih (by omega) _ e
        rw [show r=j-34+↑(r-(j-34)).toNat by omega,
          shield g p t (by omega) _ (by omega),shield f q t (by omega) _ (by omega)]
      intro i l
      rw [HiddenTile.advance,HiddenTile.advance,s _ (by omega),s _ (by omega),s _ (by omega)]
  exact u 18 (by decide)

def changed (x : Row) (j : Int) (d : Bool) := edit x (j-549) d

theorem Mounted.switched (h : Mounted x j b c) (d : Bool) :
    let y := changed x j d
    let z := frame y (c.ticks-41)
    frame x 41 (j-60)=b ∧ y (j-60)=d ∧
    (∀r,r≠j-60 → y r=frame x 41 r) ∧
    (∀i,i≤c.size → Register (frame y (Thread.due i-41)) (cut (j-549) i)
        (Thread.folded d c.gates i)) ∧
    X z (j-↑c.width) (c.eval d) ∧
    ∀i,i<j-↑c.width → z i=frame x c.ticks i := by
  have r : j-549+489=j-60 := by omega
  obtain ⟨s,p,e⟩ := h.sender.switched d
  rw [Stage.sync] at p e
  have g := h.ready.input
  have f : Strip (frame (changed x j d) (due c.cycles-41))
      (c.port j-34) 34 (armed (turn c.resident c.cycles)) := by
    intro i l
    rw [changed,e _ (by unfold Stage.port;omega)]
    exact g i l
  have a := release f p
  have u := sameWest e f p h.ready.pulse
  have t : c.ticks=due c.cycles+18 := by unfold Stage.ticks due time;omega
  have l : c.ticks-41=due c.cycles-41+18 := by unfold due time at *;omega
  dsimp only
  refine ⟨by rw [←r];exact h.sender.gate.marker,?_,?_,s,?_,?_⟩
  · rw [changed,edit,Forward.put,if_pos (by omega)]
  · intro i z
    rw [changed,edit,Forward.put,if_neg (by omega)]
  · rw [l,Ruler.add,←Stage.atPort]
    exact a
  rw [l,t,Ruler.add,Ruler.add x,←Stage.atPort]
  exact u

theorem Mounted.branch (h : Mounted x j b c) (P : Word)
    (s : Stock x (c.port j-34)
      (prepare c.resident c.cycles (StripPlan.bits (Burst.program true true P)))
      (StripPlan.width (Burst.program true true P))) (d : Bool) :
    let z := frame (changed x j d) (c.ticks-41)
    let r := j-↑c.width
    Burst.Ytape z r P.length=Burst.capture P (c.eval d) ∧
    Burst.Ztape z r P.length=Burst.result P (c.eval d) := by
  obtain ⟨_,_,_,_,a,e⟩ := h.switched d
  have g := h.ready.restored s
  rw [Stage.atPort] at g
  apply continueHigh a
  intro i l
  rw [e _ (by omega)]
  exact g _ l

end Rule30.TrackSpool.Spindle.Watch
