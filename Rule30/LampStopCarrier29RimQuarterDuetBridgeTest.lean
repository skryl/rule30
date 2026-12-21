import Rule30.LampStopCarrier29RimQuarterDuetBridgeDock

/-! Invert one generated operand at an arbitrary stage, keeping every bank
and the entire detector preparation. The all-time alarm then evaluates the
remaining program from the other branch. The original orbit has no edits. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
namespace Chain
open Grid.Revisit.PhaseCounter
open Borrow
open HiddenTile.Register (detector)

/-- A relative launch into a preloaded detector. -/
theorem dockAt {x : Row} {N T m : Nat} {b : Bool}
    (g : Rearm.West (frame x m) (N+11)=Sensor.endTape T)
    (p : frame x m (-↑(N+10:Nat))=(!b)) :
    Landing.Boundary (Sensor.translate x (↑m-↑(N+10:Nat)-Dock.port T)) T m b := by
  constructor
  · intro i l
    have a : frame x m (-↑(N+11+(Dock.port T-i-1).toNat:Nat))=
        Sensor.endTape T (Dock.port T-i-1).toNat := congrFun g _
    rw [Ruler.frame,Sensor.endTape,show Dock.port T-↑(Dock.port T-i-1).toNat-1=i by omega] at a
    rw [Sensor.move]
    exact (congrArg (run x m) (by omega)).trans a
  rw [Sensor.move]
  exact (congrArg (run x m) (show _= -↑(N+10:Nat)+↑m by omega)).trans p

theorem reached {x : Row} {n t k T : Nat} {d : Bool}
    (h : Rearm.Machine (frame x t) n (code d k) (closer d T)) :
    Landing.Boundary (Sensor.translate x
      (↑(t+moment d 0:Nat)-↑(n+9717+10:Nat)-Dock.port T)) T (t+moment d 0)
      (!decide (0<k)) := by
  obtain ⟨_,u,w⟩ := attached (s:=Sensor.install false d 0 (Sensor.endTape T)) h
  obtain ⟨a,b⟩ := Sensor.relay u (by omega) w (by omega) (by intro h;contradiction)
  apply dockAt
  · rw [Ruler.add]
    exact a
  rw [Ruler.add]
  rw [Sensor.active,Sensor.answer,(coding _ _).2.2.2] at b
  exact b

def site (w : List Bool) (p u : Program) :=
  (↑(contact w u):Int)-↑(cut w u+10:Nat)-shiftTo w p
def inverted (w : List Bool) (p u : Program) : Row := fun i =>
  if i=site w p u then !(run (board w p) (contact w u) i)
  else run (board w p) (contact w u) i
def experiment (w : List Bool) (p u : Program) (t : Nat) :=
  if t<contact w u then run (board w p) t
  else run (inverted w p u) (t-contact w u)
def alternate (w : List Bool) (u : Program) (a : Bank) (v : Program) :=
  eval v (Return.tally (!decide (0<decision w u)) a)

variable (w : List Bool) (u : Program) (a : Bank) (v : Program)
    (p : Program)

theorem later (t : Nat) (l : contact w u≤t) :
    Rightmost (experiment w p u t) (run (board w p) t)
      (site w p u+↑(t-contact w u:Nat)) := by
  have e : Rightmost (inverted w p u) (run (board w p) (contact w u)) (site w p u) := by
    constructor
    · simp [inverted]
    intro i g
    rw [inverted,if_neg (by omega)]
  have z := e.after (t-contact w u)
  rw [←run_add,Nat.add_sub_of_le l] at z
  rwa [experiment,if_neg (by omega)]

theorem shifted :
    inverted w p u=Sensor.translate (change (frame (raw w p) (contact w u))
      (cut w u) true) (shiftTo w p-↑(contact w u)) := by
  funext i
  have h := transported w p (contact w u) (i+(shiftTo w p-↑(contact w u)))
  rw [show i+(shiftTo w p-↑(contact w u))+↑(contact w u)-shiftTo w p=i by omega] at h
  rw [inverted,Sensor.translate,change,if_pos rfl,h,site]
  split <;> split <;> first | rfl | omega

theorem remaining :
    contact w (u++a::v)=contact w u+(cost a+time false v+moment false 0) := by
  rw [clock,clock,onset,onset,duration,lastMode,mode,time,elapsed]
  omega

theorem bound :
    Landing.Boundary (inverted w (u++a::v) u)
      (contact w (u++a::v)) (cost a+time false v+moment false 0)
      (!decide (0<alternate w u a v)) := by
  have h := switch (u:=u) (a:=a) (v:=v) (armed w (u++a::v))
  dsimp only at h
  rw [probe,←Ruler.add,←Ruler.add,lastMode,mode] at h
  have z := reached h
  rw [shifted,show shiftTo w (u++a::v)-↑(contact w u)=
    ↑(cost a+time false v+moment false 0:Nat)-↑(cut w (u++a::v)+10:Nat)-
      Dock.port (contact w (u++a::v)) by
        unfold shiftTo Sensor.position
        rw [remaining]
        omega]
  rw [location w (u++a::v),origin,distance,size,
    ←Nat.add_assoc (Carrier29.port (copies 16 w)) (size u) (span a+size v),
    ←Nat.add_assoc (Carrier29.port (copies 16 w)+size u) (span a) (size v),
    clock w u,onset,Nat.add_assoc (Fan.base (copies 16 w)) (time true u) (moment (mode true u) 0)]
  exact z

theorem toggled (t : Nat) :
    detector.fires (experiment w (u++a::v) u t) ↔
      t=Dock.date (contact w (u++a::v)) ∧ alternate w u a v=0 := by
  rw [experiment]
  split
  · rw [alarm]
    have l : contact w (u++a::v)≤Dock.date (contact w (u++a::v)) := by
      unfold Dock.date HiddenTile.Turn.report
      omega
    have z := remaining w u a v
    omega
  rw [(bound w u a v).detect (k:=contact w u) (by rw [remaining];omega),
    Nat.sub_add_cancel (by omega)]
  simp

end Chain
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
