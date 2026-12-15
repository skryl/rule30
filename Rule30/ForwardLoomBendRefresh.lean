import Rule30.ForwardLoomBendListen

/-! Vary the stored cell and the newly written one independently.
The latter fixes both the physical reread and every subsequent
queue state, including the fixed, continuously active detector. -/
namespace Rule30.ForwardLoom.Bend.Intake
open HiddenTile
open HiddenTile.Fir (view)
open HiddenTile.Willow (pair Slot)
open HiddenTile.Twig (Feed state)
open HiddenTile.Cascade (set)

def aim (x : Row) := view x (-16876)
def replace (x : Row) (u v : Bool) := set (set x (-13) (!u)) (-8) v

variable {x : Row} {q a : Bool} {f : Feed} {d : Nat}

theorem fromPacket (g : Armed (run x d) q (Ivy.supply f 0)) (l : d<128278) :
    Starts (aim x) (d+11) f (pair q (run x d (-8))) := by
  refine ⟨?_,fun t h => by omega⟩
  rw [Ivy.Ready,Ivy.machine,aim,Fir.view_run]
  have e (z : Row) : view (view z (-16876)) 16856=view z (-20) := by
    funext j
    rw [view,view,view,show (-16876:Int)+(16856+j)= -20+j by omega]
  rw [e,run_add]
  exact g.receive

theorem Armed.changed (g : Armed x q (Ivy.supply f 0)) (u v : Bool) :
    Starts (aim (replace x u v)) 11 f (pair u v) := by
  have e := fromPacket (x:=replace x u v) (d:=0) ((g.firstEdit u).secondEdit v) (by decide)
  rwa [run,show replace x u v (-8)=v by simp [replace,Cascade.set]] at e

theorem Contact.change (g : Contact x a q (Ivy.supply f 0)) (u : Bool) :
    Starts (aim (set x 0 u)) 27 f (pair q (!u)) := by
  obtain ⟨r,h⟩ := (g.program u).2.natural
  have e := fromPacket (d:=16) (x:=set x 0 u) (q:=q) (f:=f)
    (by rw [show 16=10+6 by decide,run_add];exact h) (by decide)
  rw [show 16=10+6 by decide,run_add] at e
  have a : run (run (set x 0 u) 10) 6 (-8)=(!u) := r.2.1
  rwa [a] at e

theorem Turn.change (g : Turn x a q (Ivy.supply f 0)) (v : Bool) :
    Starts (aim (set x (-4) v)) 17 f (pair q v) := by
  obtain ⟨r,h⟩ := g.program v
  have e := fromPacket h (by decide)
  have a : run (set x (-4) v) 6 (-8)=v := r.2.1
  rwa [a] at e

theorem Contact.replay (g : Contact x a q (Ivy.supply f 0)) (u v : Bool) :
    let z := replace (run x 16) u v
    run z 4 (-4)=v ∧ Starts (aim z) 11 f (pair u v) := by
  refine ⟨?_,g.writer.1.changed u v⟩
  have l : run (replace (run x 16) u v) 4 (-4)=run (set (run x 16) (-8) v) 4 (-4) := by
    apply light_cone
    intro i h _
    rw [replace,Cascade.set,Cascade.set,Cascade.set,if_neg (show i≠ -13 by omega)]
  rw [l,show 16=10+6 by decide,run_add]
  exact g.natural.2.natural.1.2.2.2 v

theorem stored {u : Nat} {i : Slot} (g : Starts x u f i) (k : Nat) :
    Willow.pair (run x (u+Ivy.period*k) 16860) (run x (u+Ivy.period*k) 16863)=state f 0 i k := by
  rw [run_add]
  exact Ivy.Fifo.actual g.1 k

theorem addresses (n : Nat) (q b : Bool) (f : Feed) :
    let x := board n q b f
    run x (date n+16) 16863=(!q) ∧ run x (date n+16) 16868=b ∧
    run x (date n+20) 16872=b ∧ run x (setup n) 16860=q ∧ run x (setup n) 16863=b := by
  obtain ⟨h,e,l⟩ := writing n q b (Ivy.supply f 0)
  have w := Willow.cells (onboard n q b (Ivy.supply f 0))
  rw [Willow.pair.left,Willow.pair.right] at w
  dsimp only [board,line]
  rw [Fir.view_run,Fir.view_run,Fir.view_run]
  exact ⟨h.first,e,l,w⟩

end Rule30.ForwardLoom.Bend.Intake
