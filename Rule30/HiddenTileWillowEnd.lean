import Rule30.HiddenTileWillowRun

/-! Present the selected bit of the two-slot register to a final
ordinary singleton task. Its own generated output drives Elm. -/
namespace Rule30.HiddenTile.Willow
open Fir (view)
open Recurrent (frame)
open Two.Feedback.Five (Held State packet)
open Difference.Pivot.Port (Card)
open Routing (Op)

abbrev Test := Slot → Bool
def choose (p : Test) (s : State) : State := if p (unpack s) then 2 else 0
def pick : Op := ⟨5,6,20,4⟩
def identity : Card := ⟨false,true⟩
def last := Elm.last identity
def terminal (p : Test) := static (choose p) (pick.load last)
def dock (x : Row) := view (run x 135) (-61)
def Final (x : Row) (i : Slot) (p : Test) := Held x (terminal p) (encode i)

variable {p : Test} {i : Slot} {x : Row}

theorem pick.safe : Willow.pick.Safe := by constructor <;> decide +kernel

theorem pick.bit (p : Test) (i : Slot) (g : Held x (pick.load last) (choose p (encode i))) :
    pick.turn x 0=p i := by
  have q := (Routing.Op.readied pick.safe g.base).1
  have f : Packet.Has x (-6) 14
      (Plan.Packed.join 1 6 20 (packet (choose p (encode i)))) :=
    Packet.Has.append (j:= -6) (n:=6) (m:=8) q (by rw [show (-6:Int)+↑(6:Nat)=0 by decide];exact g.data)
  have v := f.after (m:=1) 5 (by decide) 0 (by decide)
  change _=run x 5 (-6+5+0) at v
  change run x 5 (0+5-6)=_
  rw [show (0:Int)+5-6= -6+5+0 by decide,←v,choose,unpack.encode]
  cases a : p i <;> decide

theorem Final.ready (g : Final x i p) :
    Elm.Loaded (fun _ => identity) 0 0 (dock x) ∧ dock x 0=p i := by
  have a := route (f:=choose p) (y:=pick.load last) g
  have h : pick.turn (frame x 10)=dock x := by
    funext j
    have e : frame x 10=view (run x 130) (-60) := by
      funext j;rw [frame,view,show 13*10=130 by decide];congr 1;omega
    rw [e,Routing.Op.turn,dock,Fir.view_run,←run_add,view,view]
    change run x 135 (-60+(j+5-6))=_
    congr 1;omega
  rw [←h]
  exact ⟨(Routing.Op.readied pick.safe a.base).2,pick.bit _ _ a⟩

theorem Final.raw (g : Final x i p) :
    Spruce.Window (Oak.window (dock x)) (p i) ∧
    (Cedar.occupied (Oak.window (dock x)) ↔ p i=true) := by
  have a := g.ready.1.inputs (Nat.le_refl _)
  have e (b : Bool) : identity.use b=b := by cases b <;> rfl
  rw [e,g.ready.2] at a
  exact ⟨a,(Cedar.transcript a 0).2.2.2.2.2⟩

theorem Final.launch (g : Final x i p) :
    Elm.Sent (view (run (dock x) 12965) (-8695)) (p i) := by
  have a := g.ready.1.deliver
  have e (b : Bool) : identity.use b=b := by cases b <;> rfl
  rwa [e,g.ready.2] at a

end Rule30.HiddenTile.Willow
