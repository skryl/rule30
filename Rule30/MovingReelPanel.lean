import Rule30.MovingReelOutlet

/-! The first layer is computed from five letters. The sole
choice of exit depends on the two raw letters C and E. -/
namespace Rule30.MovingReel
open HiddenTile

def front (b c d e : Bool) := grow b c d ++ insert c d e

def control (b c d e : Bool) := Holly.loadAll (front b c d e) (outlet (c ^^ e))

theorem front.orders (b c d e f : Bool) :
    Holly.eval (front b c d e) (inlet f)=digits f (rule b c d) (rule c d e) := by
  rw [front,joinEval,inlet,grow.eval,insert.eval]

theorem exitChoice (b c d e : Bool) : rule b c d=false → rule c d e=(c ^^ e) :=
  by decide +revert

theorem panel {x : Row} {b c d e f : Bool}
    (h : Holly.Packet x (control b c d e) (inlet f)) :
    Triple (run (Recurrent.frame x 7922) 15) (-6) f (rule b c d) (rule c d e) := by
  have v : Holly.Packet x (Holly.loadAll (front b c d e ++ []) (outlet (c ^^ e))) (inlet f) :=
    by rw [List.append_nil];exact h
  have r := Holly.execute (fs:=front b c d e) (gs:=[]) v
  rw [front.orders,show (front b c d e).length=9 by rfl,Holly.loadAll] at r
  have t := discharge r (exitChoice b c d e)
  rw [←Recurrent.frame_add] at t
  exact t

theorem placed (x : Row) (j : Int) :
    run (Recurrent.frame (enter (run x 69)) 7922) 15 j=run x 103070 (j-47566) := by
  have a : Recurrent.frame (enter (run x 69)) 7922 =
      fun i => run x 103055 (i-47566) := by
    funext i
    unfold Recurrent.frame enter
    rw [Recurrent.translate,←run_add]
    congr 1 <;> omega
  rw [a,Recurrent.translate,←run_add]

theorem Linked.placed {x : Row} {a b c d e : Bool}
    (h : Linked x (control b c d e) a b c) (z : Bool) :
    Triple (run (launch x z) 103070) (-47572) (rule a b c ^^ z) (rule b c d) (rule c d e) := by
  have r := panel (h.receive z)
  intro i l
  have q := r i l
  rw [MovingReel.placed] at q
  rw [show (-6:Int)-4+↑i-47566=(-47572:Int)-4+↑i by omega] at q
  unfold launch
  exact q

end Rule30.MovingReel
