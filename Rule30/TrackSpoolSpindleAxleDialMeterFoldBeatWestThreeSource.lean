import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeTrial

/-!
One row projects the source prefix and starts the periodic controller.
The actual generated mark selects a mode. A separate causal test edits
one site of the running source and reaches the alternate mode on the
same schedule. The preset command is independent of that mark.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
open Carrier (ray)
open Rule30.Transit.West
open Ruler (frame)
open Bank (Mark)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
set_option maxRecDepth 7400
set_option maxHeartbeats 3900000
set_option Elab.async false

def machine (P w : Word) (f : Reel.Mask) (j m : Nat) (e u q : Bool) :=
  mount (Meter.origin P w f j) (Guard.startTime P w) m e u q

structure Live (x : Row) (n t : Nat) (p : Int) (b e u q : Bool) : Prop where
  before : t<n
  mark : Rule30.run x t p=b
  phase : 3∣n
  original : Loader (ray x n) b e u q
  outside : ∃i,Pulse.Blank x i
  diagnostic : ∀d,Guard.trial x t p d p=d ∧
    (∀i,i≠p → Guard.trial x t p d i=Rule30.run x t i) ∧
    Loader (trial x t p d n) d e u q

variable {x : Row} {n t k m : Nat} {p : Int} {b e u q : Bool} {P w : Word}

theorem Live.actual (h : Live x n t p b e u q) : Running x (n+1620) b e u q :=
  h.original.runAll

theorem Live.causal (h : Live x n t p b e u q) (d : Bool) :
    Running (trial x t p d n) 1620 d e u q := by
  have g : ray (trial x t p d n) 0=trial x t p d n := by
    funext i
    simp only [ray,Rule30.run,Int.natCast_zero,Int.sub_zero]
  apply Loader.runAll (t:=0)
  rw [g]
  exact (h.diagnostic d).2.2

theorem Live.west (h : Live x n t p b e u q) (i : Int)
    (l : i≤ -(↑(36*(n+1218):Nat):Int)) : x i=wall i := h.original.tail h.phase i l

theorem live (w : Word) (f : Reel.Mask) (j : Nat) (g : P[0]?=some true)
    (l : 0<m) (e u q : Bool) :
    Live (machine P w f j m e u q) (issuedAt (Guard.startTime P w) m)
      (Guard.age w) (point P w Guard.sense m) (Tap.signal w j) e u q := by
  let D := Reel.echo P (Pass.depth w) f
  let T := Guard.startTime P w
  obtain ⟨a,o⟩ := Tap.accepted w j
  have h := Bank.selected (D:=D) (w:=w) a o g
  have z := (Axle.exterior (D:=D) (w:=w) (Tap.position w j) a o g).2
  obtain ⟨phase,ready⟩ := start h.boot l e u q
  have r := preserveInput (Meter.origin P w f j) T m e u q
  have y := Guard.ahead T m Guard.sense.length
  have before : Guard.age w≤T := h.early
  have p : 0≤Bank.probe P (Pass.depth w) (P.length+1) 0+6 := by have := h.place;change 0≤Bank.probe P (Pass.depth w) D.width 0+6;omega
  refine ⟨by change Guard.age w<issuedAt T m;unfold issuedAt date;omega,?_,phase,ready,?_,?_⟩
  · have v := r.front (Guard.age w) _ p
    rw [home,focus,view,frame,
      show -(shift T m Guard.sense.length)+(Bank.probe P (Pass.depth w) (P.length+1) 0+6)+
          ↑(Guard.age w)=point P w Guard.sense m by unfold point Guard.pin;unfold T;omega] at v
    exact v.trans h.raw
  · refine ⟨↑(Bank.eastSize P w (Pass.depth w) (P.length+1))-shift T m Guard.sense.length,?_⟩
    intro i a
    have v := r (i+shift T m Guard.sense.length) (by omega)
    rw [home,view,show -(shift T m Guard.sense.length)+(i+shift T m Guard.sense.length)=i
      by omega] at v
    exact v.trans (z _ (by change ↑(Bank.eastSize P w (Pass.depth w) (P.length+1))<i+shift T m Guard.sense.length;omega))
  intro d
  exact ⟨if_pos rfl,fun _ h=>if_neg h,changed h d l e u q⟩

def Projection (P w : Word) (f : Reel.Mask) (j m : Nat) (e u q : Bool) :=
  let r := Pass.depth w
  let T := Guard.startTime P w
  let z := home (machine P w f j m e u q) T m Guard.sense.length
  ∀i,i≤Reel.limit w →
    Tap.observe P (view z (-Axle.edge P r (P.length+1))) r (Tap.position w j) w.length i=
      iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i)

theorem projection (h : w.length%2^(k+2)=2^k)
    (P : Word) (f : Reel.Mask) (j m : Nat) (e u q : Bool) :
    Projection P w f j m e u q := by
  let D := Reel.echo P (Pass.depth w) f
  have r := preserveInput (Meter.origin P w f j) (Guard.startTime P w) m e u q
  intro i a
  exact ((preserve (D:=D) r).same a).trans (Reel.through P f h a)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
