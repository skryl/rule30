import Rule30.ForwardLoomBarrierStage

/-! No detector word ahead of the pulse. Only the lower part
of each passing block enters the argument. -/
namespace Rule30.ForwardLoom.Barrier
open HiddenTile Weave
open Scale (detector pin stop)
open Ruler (frame)

variable {X : Nat → Row} {B j : Int} {s : Bool} {bs : List Block}
    {a t : Nat} {w : Script} {k : Nat}

theorem Safe.physical (h : Safe X B) (r : Nat) (u : t≤B) :
    detector.fires (X (r+t)) ↔ detector.fires (run (X r) t) := by
  have g : ∀ i≤(0:Int),X (r+t) i=run (X r) t i := fun i l => h.window _ _ _ (by omega)
  have v (x : Row) : detector.fires x ↔ Strip x (-64) 65 Scale.mark := by
    have e := Scale.fires x 0
    rw [run,Ruler.origin,Int.natCast_zero,Int.sub_zero] at e
    exact e
  rw [v,v]
  exact forall_congr' fun i => forall_congr' fun l => by rw [g _ (by omega)]

theorem Stage.ahead (h : Safe X B) (q : Stage X B a j s bs)
    (high : 1095≤B) (l : j-↑(width bs)≤ -↑(a+t:Nat)-23)
    (g : -↑a+612≤j-↑(width bs)+↑(time bs s)) :
    ¬detector.fires (X (a+t)) := by
  induction bs generalizing t a j s with
  | nil => rw [time] at g;omega
  | cons b bs ih =>
    by_cases f : delay b s≤t
    · rw [width] at l
      rw [width,time] at g
      have z := ih (q.next h) (t:=t-delay b s) (by omega) (by omega)
      rwa [show a+delay b s+(t-delay b s)=a+t by omega] at z
    have bnd := (gap b s).1
    intro e
    have v := (Scale.fires (X (a+t)) 0).mp e
    rw [Ruler.origin,Int.natCast_zero,Int.sub_zero] at v
    apply Scale.approach q.live (t:=t) l (by omega)
    apply Scale.last
    intro i r
    rw [←h.cone _ _ _ (by omega),moving,
      show -↑(a+t:Nat)-64+↑i+↑(a+t:Nat)= -64+↑i by omega]
    exact v i r

theorem Safe.approach (h : Safe X B) (q : Balance.Setup (X 0) w k)
    (e : X 0 (pin w)=s) (f : k≤score w s) (l : pin w+591≤B)
    (g : t+23≤stop w k) : ¬detector.fires (X t) := by
  have u := Scale.bound _ _ _ f
  have b : 1095≤B := by rw [(Scale.layout w k).1] at l;omega
  by_cases r : wait s≤t
  · have a := h.first q.1 e (by unfold pin at l;omega)
    have x := Scale.geometry w k
    rw [duration] at u
    have z := a.ahead h b (t:=t-wait s) (by omega) (by omega)
    rwa [Nat.add_sub_of_le r] at z
  have y : wait s≤725 := by cases s <;> decide
  have d := h.physical 0 (t:=t) (by omega)
  rw [Nat.zero_add] at d
  rw [d]
  exact q.quiet e f (by omega)

end Rule30.ForwardLoom.Barrier
