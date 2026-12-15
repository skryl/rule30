import Rule30.HiddenTileWillowContact

/-! Four physical states and a conditional transition driven by
the generated child. Each static map has exactly ten turns. -/
namespace Rule30.HiddenTile.Willow
open Two.Feedback.Five (State packet Held)
open Two.Feedback.Five.Maps (compile)
open Two.Feedback.Control
open Two.Feedback
open Recurrent (frame frame_add)

structure Job where
  before : Slot → Slot
  after : State → Slot
  datum : Bool

def unpack (s : State) : Slot := [0,1,2,0,3][s.val]!
def Job.first (q : Job) (s : State) := encode (q.before (unpack s))
def Job.last (q : Job) (s : State) := encode (q.after s)
def Job.apply (q : Job) (b : Bool) (i : Slot) := q.after (result b (q.before i))
def Job.pass (q : Job) (i : Slot) := q.apply q.datum i
def static (f : State → State) (y : Row) := Five.Maps.load (compile f) y
def Job.make (q : Job) (y : Row) :=
  static q.first (Dense.load (program q.datum) (static q.last y))
def Start (x : Row) (i : Slot) (q : Job) (y : Row) := Held x (q.make y) (encode i)
def observe (x : Row) := tape (frame x 10)
def contactAt (x : Row) := frame x 18

variable {q : Job} {x y : Row} {s : State} {i : Slot}

theorem unpack.encode (i : Slot) : unpack (Willow.encode i)=i :=
  (by decide : ∀j : Slot,unpack (Willow.encode j)=j) i

theorem route {f : State → State} (h : Held x (static f y) s) :
    Held (frame x 10) y (f s) := by
  have a : Five.Maps.Live x (compile f ++ []) y s := by rw [List.append_nil];exact h
  exact Five.Maps.Live.route f a

theorem Start.ready (g : Start x i q y) :
    Ready (frame x 10) (q.before i) q.datum (static q.last y) := by
  have a := route (f:=q.first) (y:=Dense.load (program q.datum) (static q.last y)) g
  rwa [Job.first,unpack.encode] at a

theorem Start.raw (g : Start x i q y) : Event (observe x) q.datum := g.ready.raw

theorem Start.mouth (g : Start x i q y) :
    Mouth (contactAt x) (q.before i) q.datum (static q.last y) := by
  rw [contactAt,show 18=10+8 by decide,frame_add]
  exact g.ready.mouth

theorem Start.pins (g : Start x i q y) :
    observe x 32=(!q.datum) ∧ contactAt x (-11)=(!q.datum) :=
  ⟨g.ready.pins.1,g.mouth.select⟩

theorem Start.step (g : Start x i q y) : Held (frame x 32) y (encode (q.pass i)) := by
  rw [show 32=10+12+10 by decide,frame_add,frame_add]
  exact route (f:=q.last) g.ready.send

theorem Start.edited (g : Start x i q y) :
    Held (frame (Mast.flip (contactAt x) (-11)) 14) y (encode (q.apply (!q.datum) i)) := by
  rw [show 14=4+10 by decide,frame_add]
  exact route (f:=q.last) (exit g.mouth.swap)

end Rule30.HiddenTile.Willow
