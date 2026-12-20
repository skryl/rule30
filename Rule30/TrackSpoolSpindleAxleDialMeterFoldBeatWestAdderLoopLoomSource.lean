import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomTrial

/-!
One row projects the source prefix and starts an indefinitely repeating instruction sequence.
The actual generated mark supplies the first flag. A separate causal test edits
one site of the running source and reaches the alternate execution on the
same schedule. The operand program is independent of that mark.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
open Carrier (ray)
open Rule30.Transit.West
open Ruler (frame)
open Bank (Mark)

open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
set_option maxRecDepth 7400
set_option maxHeartbeats 3900000
set_option Elab.async false

def machine (P w : Source) (f : Reel.Mask) (j m : Nat) (data : Code) :=
  beam (Meter.origin P w f j) (Guard.startTime P w) m data

structure Live (x : Row) (n t : Nat) (p : Int) (b : Bool) (data : Code) : Prop where
  before : t<n
  mark : Rule30.run x t p=b
  original : Held x n 0 (loop data) (!b)
  outside : ∃i,Pulse.Blank x i
  diagnostic : ∀d,Guard.trial x t p d p=d ∧
    (∀i,i≠p → Guard.trial x t p d i=Rule30.run x t i) ∧
    Placed (trial x t p d n) data (!d)

variable {x : Row} {n t k m : Nat} {p : Int} {b : Bool} {data : Code} {P w : Source}

theorem Live.causal (h : Live x n t p b data) (d : Bool) :
    Held (trial x t p d n) 0 0 (loop data) (!d) := by
  apply held
  rw [show ray (trial x t p d n) 0=trial x t p d n by
    funext i;simp only [ray,Rule30.run,Int.natCast_zero,Int.sub_zero]]
  exact (h.diagnostic d).2.2

theorem Live.west (h : Live x n t p b data) (l : data≠[]) : Regular x (n+ticks data) :=
  preperiod l h.original.input

theorem Live.output (h : Live x n t p b data) (l : data≠[]) (k : Nat) :
    let a := n+ticks data*k
    let j := 6*(data.length:Int)*↑k
    let i := j+8-↑a
    Trace x a j (state data (!b) k) data ∧
    Rule30.run x a i=state data (!b) k ∧
    ∀d,Rule30.run (Guard.trial x t p d) (a-t) i=state data (!d) k := by
  obtain ⟨w,u⟩ := h.original.forever l k
  simp only [Int.zero_add] at w u
  refine ⟨u,w.read,?_⟩
  intro d
  have z := ((h.causal d).forever l k).1.read
  simp only [Nat.zero_add,Int.zero_add] at z
  rw [ray,trial,Guard.probe,frame,←run_add,
    show n-t+ticks data*k=n+ticks data*k-t by have := h.before;omega] at z
  rw [show -(↑n:Int)+(6*↑data.length*↑k+8-↑(ticks data*k:Nat))-↑(ticks data*k:Nat)+↑(ticks data*k:Nat)=
    6*↑data.length*↑k+8-↑(n+ticks data*k:Nat) by omega] at z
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
  have ready := activate h.boot l data
  have r := keep (Meter.origin P w f j) T m data
  have y := Guard.ahead T m Guard.sense.length
  have before : Guard.age w≤T := h.early
  have p : 0≤Bank.probe P (Pass.depth w) (P.length+1) 0+6 := by have := h.place;change 0≤Bank.probe P (Pass.depth w) D.width 0+6;omega
  refine ⟨by change Guard.age w<issue T m;unfold issue West.date;omega,?_,ready,?_,?_⟩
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

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
