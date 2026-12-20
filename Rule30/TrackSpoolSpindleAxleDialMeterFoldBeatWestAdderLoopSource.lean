import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopTrial

/-!
One row projects the source prefix and starts the conditional instruction sequence.
The actual generated mark supplies the first flag. A separate causal test edits
one site of the running source and reaches the alternate execution on the
same schedule. The operand program is independent of that mark.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop
open Carrier (ray)
open Rule30.Transit.West
open Ruler (frame)
open Bank (Mark)

open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
set_option maxRecDepth 7400
set_option maxHeartbeats 3900000
set_option Elab.async false

def point (P w : Source) (m : Nat) :=
  Guard.pin (Bank.probe P (Pass.depth w) (P.length+1) 0) (Guard.age w)
    (offset (Guard.startTime P w) m)

def machine (P w : Source) (f : Reel.Mask) (j m : Nat) (data : Code) :=
  beam (Meter.origin P w f j) (Guard.startTime P w) m data

structure Live (x : Row) (n t : Nat) (p : Int) (b : Bool) (data : Code) : Prop where
  before : t<n
  mark : Rule30.run x t p=b
  phase : 3∣n
  original : Slot x n (wire data) (entry false (!b))
  outside : ∃i,Pulse.Blank x i
  diagnostic : ∀d,Guard.trial x t p d p=d ∧
    (∀i,i≠p → Guard.trial x t p d i=Rule30.run x t i) ∧
    Joint (trial x t p d n) (wire data) (entry false (!d))

variable {x : Row} {n t k m : Nat} {p : Int} {b : Bool} {data : Code} {P w : Source}

theorem Live.run (h : Live x n t p b data) : Running x n 0 data (!b) :=
  h.original.cursor

theorem Live.causal (h : Live x n t p b data) (d : Bool) :
    Running (trial x t p d n) 0 0 data (!d) := by
  have g : ray (trial x t p d n) 0=trial x t p d n := by
    funext i
    simp only [ray,Rule30.run,Int.natCast_zero,Int.sub_zero]
  apply Slot.cursor
  rw [Slot,g]
  exact (h.diagnostic d).2.2

theorem Live.west (h : Live x n t p b data) (i : Int)
    (l : i≤ -(↑(36*(n+ticks data):Nat):Int)) : x i=Three.wall i :=
  tapeTail h.phase i l h.original.west.left

theorem Live.output (h : Live x n t p b data) :
    let i := 6*(data.length:Int)+8-↑(n+ticks data:Nat)
    Rule30.run x (n+ticks data) i=final (!b) data ∧
    ∀d,Rule30.run (Guard.trial x t p d) (n+ticks data-t) i=final (!d) data := by
  refine ⟨by simpa using h.run.last,?_⟩
  intro d
  have z := (h.causal d).last
  simp only [Nat.zero_add,Int.zero_add] at z
  rw [trial,Guard.probe,frame,←run_add,
    show n-t+ticks data=n+ticks data-t by have := h.before;omega] at z
  rw [show -(↑n:Int)+(6*↑data.length+8-↑(ticks data))-↑(ticks data)+↑(ticks data)=
    6*↑data.length+8-↑(n+ticks data:Nat) by omega] at z
  exact z

theorem live (w : Source) (f : Reel.Mask) (j : Nat) (g : P[0]?=some true)
    (l : 0<m) (data : Code) :
    Live (machine P w f j m data) (issue (Guard.startTime P w) m)
      (Guard.age w) (point P w m) (Tap.signal w j) data := by
  let D := Reel.echo P (Pass.depth w) f
  let T := Guard.startTime P w
  obtain ⟨a,o⟩ := Tap.accepted w j
  have h := Bank.selected (D:=D) (w:=w) a o g
  have z := (Axle.exterior (D:=D) (w:=w) (Tap.position w j) a o g).2
  obtain ⟨phase,ready⟩ := activate h.boot l data
  have r := keep (Meter.origin P w f j) T m data
  have y := Guard.ahead T m Guard.sense.length
  have before : Guard.age w≤T := h.early
  have p : 0≤Bank.probe P (Pass.depth w) (P.length+1) 0+6 := by have := h.place;change 0≤Bank.probe P (Pass.depth w) D.width 0+6;omega
  refine ⟨by change Guard.age w<issue T m;unfold issue West.date;omega,?_,phase,ready,?_,?_⟩
  · have v := r.front (Guard.age w) _ p
    rw [focus,view,frame,
      show -(offset T m)+(Bank.probe P (Pass.depth w) (P.length+1) 0+6)+
          ↑(Guard.age w)=point P w m by unfold point Guard.pin;unfold T;omega] at v
    exact v.trans h.raw
  · refine ⟨↑(Bank.eastSize P w (Pass.depth w) (P.length+1))-offset T m,?_⟩
    intro i a
    have v := r (i+offset T m) (by omega)
    rw [view,show -(offset T m)+(i+offset T m)=i
      by omega] at v
    exact v.trans (z _ (by change ↑(Bank.eastSize P w (Pass.depth w) (P.length+1))<i+offset T m;omega))
  intro d
  exact ⟨if_pos rfl,fun _ h=>if_neg h,changed h d l data⟩

def Projection (P w : Source) (f : Reel.Mask) (j m : Nat) (data : Code) :=
  let r := Pass.depth w
  let T := Guard.startTime P w
  let z := view (machine P w f j m data) (-(offset T m))
  ∀i,i≤Reel.limit w →
    Tap.observe P (view z (-Axle.edge P r (P.length+1))) r (Tap.position w j) w.length i=
      iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i)

theorem projection (h : w.length%2^(k+2)=2^k)
    (P : Source) (f : Reel.Mask) (j m : Nat) (data : Code) :
    Projection P w f j m data := by
  let D := Reel.echo P (Pass.depth w) f
  have r := keep (Meter.origin P w f j) (Guard.startTime P w) m data
  intro i a
  exact ((preserve (D:=D) r).same a).trans (Reel.through P f h a)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop
