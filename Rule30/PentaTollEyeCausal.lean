import Rule30.PentaTollEyeCard

/-! Causal test. At the instant of reception the entire
eastern half-line starting with the raw input can vary freely.
The new leading cell replaces one bit of the returning packet
and has no effect on the other bit or future western stock. -/
namespace Rule30.Penta.Toll.Eye
open Rule30.HiddenTile
open Rule30.Packet (Has)
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Routing.Op (LeftEq)
set_option Elab.async false
variable {x y z : Row} {q : Bool}

def Edge (x : Row) (q : Bool) := Has x 0 279 (center q)

theorem Set.edge (g : Set x q) : Edge (Ruler.frame x 87) q := by
  unfold Edge
  rw [←(schedule q).1,Ruler.add]
  exact (reach (Holly.Home.Nine.Edge.begin g.waited) (prior q)).1

theorem Edge.head (g : Edge x q) : Has x 0 280 (product q (x 279)) := by
  apply Rule30.Packet.Has.append g (m:=1)
  intro i l
  rw [show i=0 by omega,show (0:Int)+↑(279:Nat)+↑(0:Nat)=279 by decide]
  cases x 279 <;> rfl

theorem Edge.pair (g : Edge x q) {t : Nat} (a : t<149) :
    Strip (Ruler.frame x t) 0 2 (clock (87+t)) := by
  intro r l
  rw [Int.zero_add,((Holly.Home.Nine.Edge.begin g.head).advance (post q (x 279))).2 t a r l]
  exact later q _ ⟨t,a⟩ ⟨r,l⟩

theorem Edge.sync (g : Edge x q) (h : Edge z q) (w : LeftEq z x)
    {t : Nat} (a : t≤149) :
    LeftEq (Ruler.frame z t) (Ruler.frame x t) := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin];exact w
  | succ t ih =>
    intro j l
    have e (s : Int) (p : s<2) : Ruler.frame z t s=Ruler.frame x t s := by
      by_cases b : s<0
      · exact ih (by omega) _ b
      have r := (h.pair (show t<149 by omega) s.toNat (by omega)).trans
        (g.pair (show t<149 by omega) s.toNat (by omega)).symm
      rwa [show (0:Int)+↑s.toNat=s by omega] at r
    rw [Ruler.add,Ruler.add x,Rotor.tick,Rotor.tick,
      e _ (by omega),e _ (by omega),e _ (by omega)]

theorem portFrame (x : Row) (t : Nat) : Ruler.frame x t=drift x t t := by
  funext i
  rw [Ruler.frame,drift,Fir.view,Int.add_comm]

theorem Set.finish (g : Set x q) (l : LeftEq x (bottom (endTape y)))
    (e : ∀i : Int,i<279 → z i=Ruler.frame x 87 i) :
    Five.Held (drift z 344 59) y (state q (z 279)) := by
  have d : Edge z q := by
    intro r a
    rw [e _ (by omega)]
    exact g.edge r a
  have v := g.lower l
  rw [show 236=87+149 by decide,Ruler.add] at v
  have u := g.edge.sync d (fun i a => e i (by omega)) (Nat.le_refl 149)
  have w := normalize (q:=q) (b:=z 279) (x:=Ruler.frame z 149)
    (y:=y) (fun j a => (u j a).trans (v j a))
    ((Holly.Home.Nine.Edge.begin d.head).advance (post q (z 279))).1
  rw [frame,portFrame,more] at w
  exact w

theorem displace (x : Row) (t : Nat) (a b : Int) :
    Fir.view (drift x t a) b=drift x t (a+b) := by
  funext i
  rw [drift,drift,Fir.view,Fir.view,Fir.view,Int.add_assoc]

theorem align (x : Row) :
    Ruler.frame (sample (Holly.Home.start (drift x 10270 (-4740)))) 87=drift x 69193 (-59) := by
  rw [portFrame,sample,portFrame,displace]
  change drift (drift (drift (drift x 10270 (-4740)) 965 (-790)) _ _) _ _=_
  rw [more,more,more]
  rfl

theorem alternate (g : Boarding (drift x 10270 (-4740)) y q)
    (e : ∀i : Int,i<220 → z i=run x 69193 i) :
    Five.Held (run z 344) y (state q (z 220)) := by
  have a := g.takeoff
  have r := a.set.finish (y:=y) (z:=Fir.view z (-59)) (by
    intro j l
    rw [a.prepared _ (by omega),panel,if_pos l]) (by
      intro i l
      rw [align,Fir.view,drift,Fir.view]
      exact e _ (by omega))
  rw [drift,Fir.view_run,Fir.view] at r
  have m (z : Row) : Fir.view (Fir.view z (-59)) 59=z := by
    funext j
    rw [Fir.view,Fir.view,←Int.add_assoc]
    simp
  rw [m] at r
  exact r

theorem Card.alternate {c : Card} {p : Chart.Pair}
    (g : Five.Held x (c.load y) (addr c.mode p))
    (h : c.openEye=true) (d : c.dest p=launchState q)
    (e : ∀i : Int,i<220 → z i=run x 69193 i) :
    Five.Held (run z 344) y (state q (z 220)) := by
  rw [Card.load,if_pos h] at g
  have a := c.carries p (y:=gate (flight y)) g
  rw [d] at a
  have b := egress (y:=flight y) a
  rw [more] at b
  exact Eye.alternate b e

end Rule30.Penta.Toll.Eye
