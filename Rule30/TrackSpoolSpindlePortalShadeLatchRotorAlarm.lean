import Rule30.TrackSpoolSpindlePortalShadeLatchRotorDrive
import Rule30.GridRevisitClockRailEightCounter

/-!
A stationary all-time report of any predicate of the generated
eight-state computation. The moving output selects the speed of an
outgoing front. The clock-rail ending converts that speed to presence
or absence of the fixed vertical word 01101101 at site −6. This is
a terminal report for a finite preloaded program.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 12500
set_option maxHeartbeats 6500000

namespace Shade.Latch.Rotor.Decision.Drive.Alarm
open Grid.Revisit
open ClockRail.Machine
variable {z : List Bool} {b : Bool} {g : List Control.Act} {f : Query}

def low (f : Query) : Query := fun q=> !(f q)
def buffer (m : Nat) (g : List Control.Act) := (time m g+119)/120
def threshold (m : Nat) (g : List Control.Act) := 33*buffer m g+44
def anchor (m : Nat) (g : List Control.Act) :=
  wall m g+203*threshold m g+7847-time m g
def finish (m : Nat) (g : List Control.Act) :=
  time m g+510*threshold m g+17588

def baseRow (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) : Row :=
  fun j=>RingScan.row (tape z b g (low f)) (j-↑(anchor z.length g))
def board (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) :=
  ClockRail.Cap.close (baseRow z b g f) 11 (finish z.length g)

theorem west (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) :
    HiddenTile.Restart.Past (board z b g f) (-927-4*↑(finish z.length g)) :=
  ClockRail.Cap.past 11 (finish z.length g) (baseRow z b g f)

theorem east (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query)
    (j : Int) (l : ↑(anchor z.length g)<j) : board z b g f j=false := by
  rw [board,ClockRail.Cap.close,if_neg (by omega),baseRow,RingScan.row,if_pos (by omega)]

theorem layout (m : Nat) (g : List Control.Act) :
    ClockRail.Cap.Layout (anchor m g) (wall m g) (time m g) 11 (finish m g)
      (threshold m g+36) (threshold m g) := by
  have d : time m g≤120*buffer m g := by unfold buffer;omega
  have l := (phase m g).1
  unfold anchor finish threshold
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem shifted (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) (r : Nat) :
    drop (ClockRail.snapshot (baseRow z b g f) (anchor z.length g+r)) r=
      tape z b g (low f) := by
  funext j
  rw [drop,ClockRail.snapshot,baseRow,
    show (↑(anchor z.length g+r:Nat)-↑(r+j:Nat)-↑(anchor z.length g):Int)= -↑j by omega,
    Cadence.tape]

theorem sends (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) (r : Nat) :
    ClockRail.Post
      (steps (ClockRail.snapshot (baseRow z b g f) (anchor z.length g+r)) (time z.length g))
      (r+ray z.length g) 0 (!answer z b g f) := by
  let x := ClockRail.snapshot (baseRow z b g f) (anchor z.length g+r)
  let s := Control.load (pad g) (outlet (low f) Race.tail)
  have h : drop x (r+2+1)=Renew.adapter .keep
      (Restart.load (Binary.Field.script z) (install b s)) := by
    rw [show r+2+1=r+3 by omega,Rec.split,show drop x r=tape z b g (low f) from shifted ..]
    exact Rec.tail ..
  obtain ⟨p,d⟩ := Renew.release (by omega) h
  have bit : x (r+2)=false := congrFun (show drop x r=tape z b g (low f) from shifted ..) 2
  rw [bit] at p
  have a := Junction.Pad.charge (w:=z) (i:=0) (n:=r+2+20) (s:=install b s)
    ⟨by omega,p,d⟩
  rw [Junction.Pad.total,Nat.zero_add] at a
  have v := launch a.1 a.2.1 a.2.2
  have q := Control.execute (g:=pad g) (s:=outlet (low f) Race.tail)
    (by unfold Junction.Pad.port;omega) v
  rw [same] at q
  have e := mark (by omega) q
  have sz : r+ray z.length g=Junction.Pad.port (r+2+20) z.length+259+
      Control.width (pad g)+187 := by
    unfold ray site base Junction.Pad.port
    rw [width]
    omega
  rw [sz,time,date,age,ticks,Nat.add_zero,steps_add,steps_add _ _ (Control.ticks _),
    steps_add _ _ 199,steps_add _ 4]
  exact e

theorem delivers (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) :
    ClockRail.Cap.Line (baseRow z b g f) (anchor z.length g) (wall z.length g)
      (time z.length g) 11 (Race.gain false (!answer z b g f)*buffer z.length g)
      (!answer z b g f) := by
  have d (r : Nat) : drop (ClockRail.snapshot (baseRow z b g f)
      (anchor z.length g+r)) (r+wall z.length g)=ClockRail.idle 11 := by
    rw [Rec.split,shifted,exterior]
    rfl
  refine ⟨⟨?_,11,d⟩,d⟩
  intro r
  have u := ClockRail.Post.later (sends z b g f r) (buffer z.length g)
  rw [ClockRail.pulseAt,Nat.zero_add] at u
  rw [wall,←Nat.add_assoc]
  exact u

theorem hit (h : answer z b g f=true) :
    ClockRail.Eight.hit (board z b g f) (-6) (finish z.length g-1913) := by
  have e := delivers z b g f
  rw [h,Bool.not_true] at e
  simpa only [Nat.mul_zero,Nat.sub_zero] using
    ClockRail.Eight.pass (j:=0) (layout z.length g) e (by rfl)

theorem alarm (z : List Bool) (b : Bool) (g : List Control.Act) (f : Query) :
    ClockRail.Eight.rings (board z b g f) (-6) ↔ answer z b g f=true := by
  constructor
  · intro y
    by_cases h : answer z b g f=true
    · exact h
    exact False.elim (ClockRail.Eight.inhibited (layout z.length g) (delivers z b g f)
      (Or.inr (by simp [h])) y)
  exact fun h=>⟨_,hit h⟩

theorem tables (z : List Bool) (b : Bool) (fs : List Control.Table) (f : Query) :
    ClockRail.Eight.rings (board z b (Control.script fs) f) (-6) ↔
      f (Control.point z b fs)=true := by
  rw [alarm,answer,Control.semantics]
  rfl

end Shade.Latch.Rotor.Decision.Drive.Alarm
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
