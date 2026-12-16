import Rule30.PentaTollDoors
import Rule30.HiddenTileHollyDetector

/-! The Holly launch comes after the programmable part of a
turn. At its end all five original packets are restored exactly,
including the entire pending command stream. -/
namespace Rule30.Penta.Toll
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home
open Rule30.Two.Feedback hiding start
open Rule30.Two.Feedback.Control
open Five (Held State)
open Routing.Op (Pins)
set_option Elab.async false
variable {x y : Row} {a : State} {j : Int}

def endTape (y : Row) := Holly.batch land (entry y)
def flight (y : Row) := Launch (arm 5752 (endTape y))
def Boarding (x y : Row) (a : State) := Holly.Packet x (flight y) (seat a)

theorem Boarding.takeoff (g : Boarding x y a) :
    Launched (start x) 5752 (label (seat a)) (endTape y) := by
  obtain ⟨u,v⟩ := launch (y:=arm 5752 (endTape y)) g
  exact ⟨by decide,u,v⟩

theorem Boarding.land (g : Boarding x y a) :
    Holly.Packet (drift x 59241 4752) (entry y) (landing a) := by
  have v : Holly.Packet (Recurrent.frame (port (start x) 5752) 7) (entry y) (landing a) :=
    landed (y:=entry y) ⟨g.takeoff.receive.1,g.takeoff.receive.2⟩
  have e : Recurrent.frame (port (start x) 5752) 7=drift x 59241 4752 := by
    funext j
    rw [Recurrent.frame,port.actual,start,Fir.view_run,←run_add,Fir.view_run,←run_add,
      Fir.view,Fir.view,drift,Fir.view]
    congr 1 <;> omega
  rwa [e] at v

theorem Boarding.returned (g : Boarding x y a) : Held (drift x 59267 4740) y a := by
  have v := ingress g.land
  rw [more] at v
  exact v

theorem gatePins {n : Nat} (h : Pins x n y) : Pins (gate x) (98+n) (gate y) := by
  have v : Pins (Holly.batch exit x) (76+n) (Holly.batch exit y) := by
    intro i l u
    apply batchSame exit outGuard u
    intro k z r
    change i+19*↑(4:Nat)≤k at z
    exact h k (by omega) r
  rw [show 98+n=22+(76+n) by omega]
  exact Routing.Op.preserve doorGuard v

theorem launchSame (l : j<0)
    (h : ∀a,j+54527≤a → a<0 → x a=y a) : flight x j=flight y j := by
  rw [flight,flight,Launch,Launch]
  apply batchSame Holly.Home.send outgoing l
  intro a b _
  change j+19*↑(25:Nat)≤a at b
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t u _
    rw [Fir.view,Fir.view]
    apply armSame 5752
    intro s q r
    rw [endTape,endTape]
    apply batchSame land incoming r
    intro c d e
    change s+19*↑(7:Nat)≤c at d
    have z : Pins x (-j-54527).toNat y := fun i g m => h i (by omega) m
    exact Dense.pins inGuard z c (by change -↑(19*2+(-j-54527).toNat)≤c;omega) e
  rfl

end Rule30.Penta.Toll
