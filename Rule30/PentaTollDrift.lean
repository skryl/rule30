import Rule30.HiddenTileHollyTack
import Rule30.TwoFiveDevice

/-! Change frame after arbitrary shielded turns. This allows a
13-tick turn to consume 22 or 18 western cells in place of 19. -/
namespace Rule30.Penta.Toll
open Rule30.HiddenTile
open Rule30.HiddenTile.Ivy.Bud (Stored)
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Packet Stride Plan.Packed Routing
set_option Elab.async false
variable {x y : Row} {n k w : Nat}

def drift (x : Row) (t : Nat) (a : Int) := Fir.view (run x t) a

theorem more (x : Row) (t u : Nat) (a b : Int) :
    drift (drift x t a) u b=drift x (t+u) (a+b) := by
  funext j
  rw [drift,drift,drift,Fir.view_run,←run_add,Fir.view,Fir.view,Fir.view]
  congr 1;omega

theorem origin (x : Row) (t : Nat) : drift x t 0=run x t := by
  funext j;rw [drift,Fir.view,Int.zero_add]

theorem coordinate (x : Row) (t : Nat) (a j : Int) :
    drift x t a j=run x t (a+j) := rfl

theorem frame (x : Row) (k : Nat) :
    Recurrent.frame x k=drift x (13*k) (-6*↑k) := by
  funext j
  rw [Recurrent.frame,coordinate]
  congr 1;omega

def mixed (o : Op) (a : Nat) := evolve (join 1 o.width o.bits a) o.ticks

theorem send {o : Op} {a : Nat} {p : String} (safe : o.Safe)
    (h : Stored x (o.load y) n a) (t : elapsed (parse p)=o.ticks)
    (g : checkSteps (mixed o a) k (o.width+n) (join 1 o.width o.bits a) (parse p)=true) :
    Stored (drift x o.ticks (↑o.ticks-↑o.width)) y k (mixed o a) := by
  obtain ⟨u,v⟩ := Op.readied safe h.base
  have l : Has x (-↑o.width) o.width o.bits := u
  have r : Has x (-↑o.width+↑o.width) n a := by
    rw [show (-↑o.width:Int)+↑o.width=0 by omega]
    exact h.word
  have b := Stride.sound (l.append r) g
  rw [t] at b
  constructor
  · intro j e
    have z := v j e
    rw [coordinate]
    rw [Op.turn] at z
    rwa [show ↑o.ticks-↑o.width+j=j+↑o.ticks-↑o.width by omega]
  intro j e
  rw [b j e,coordinate]
  congr 1;omega

end Rule30.Penta.Toll
