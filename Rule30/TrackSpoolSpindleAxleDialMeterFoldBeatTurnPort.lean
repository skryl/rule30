import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurn

/-!
Two freely set adjacent inputs. The first Rule 30 step computes
their NOR at the stationary contact. Only the fixed left-hand
program enters the one-tick inverse preparation.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn
open Ruler (frame)
open Packet (Has)
open HiddenTile.Restart (under realized Past)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def load (r y : Row) (p q : Bool) : Row := fun i=>
  if i<6 then under (fun _=>1) 7 1 (Contact.launch y) i else
  if i=6 then true else if i=7 then q else if i=8 then p else r i

variable {z y : Row} {p q b : Bool}

theorem west (r y : Row) (p q : Bool) :
    ∀i,i<7 → Rule30.run (load r y p q) 1 i=Contact.launch y i := by
  let x := load r y p false
  have w := realized (x:=x) (t:=0) (d:=1) (j:=7) (c:=fun _ =>1)
    (y:=Contact.launch y) (fun _ l=>if_pos l) (by
      intro t l i a
      rw [show t=0 by omega]
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl)
  intro i l
  rw [←w i l]
  by_cases e : i=6
  · subst i
    rfl
  apply light_cone
  intro u _ k
  by_cases v : u=6
  · subst u
    rfl
  exact (if_pos (by omega : u<6) : load r y p q u=_).trans (if_pos (by omega)).symm

theorem quiet0 (h : Rule30.run z 1 (-33)=true) :
    ¬Probe.detector.fires z := by
  intro e
  have f := (Probe.fires _).mp e
  have u : z (-34)=true := f 2
  have v : z (-33)=false := f 3
  have w : z (-32)=true := f 4
  change localRule (z (-34)) (z (-33)) (z (-32))=true at h
  rw [u,v,w] at h
  contradiction

theorem launch (r y : Row) (p q : Bool) :
    Contact.Landed (load r y p q) y (result p q) 1 := by
  have w := west r y p q
  refine ⟨?_,w,?_⟩
  · intro t l
    rw [show t=0 by omega]
    apply quiet0
    have d := Contact.packed y 87 (by decide)
    rw [show (-120:Int)+↑(87:Nat)= -33 by decide,show Contact.patch.testBit 87=true by decide] at d
    exact (w _ (by decide)).trans d
  change localRule true q p=result p q
  cases p <;> cases q <;> rfl

theorem exterior (r : Row) (p q : Bool) (v : List Write.Op) :
    Past (load r (Contact.program v) p q) (-415-1152*↑v.length) := by
  intro i l
  rw [load,if_pos (by omega)]
  exact (Contact.finite_west v).underneath (j:=7) (by omega) (fun _=>1) 1 i (by omega)

theorem literal (r y : Row) (p q : Bool) :
    load r y p q 7=q ∧ load r y p q 8=p ∧
    ∀p' q' i,i≠7 → i≠8 → load r y p q i=load r y p' q' i := by
  refine ⟨rfl,rfl,?_⟩
  intro p' q' i l e
  simp only [load,l,e,if_false]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn
