import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadTrial

/-!
One row projects the source prefix and starts the two-register sequence.
The actual generated mark supplies the first high operand. A separate causal test edits
one site of the running source and reaches the alternate execution on the
same schedule. The operand program is independent of that mark.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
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

def machine (P w : Source) (f : Reel.Mask) (j m : Nat) (data : Load) :=
  beam (Meter.origin P w f j) (Guard.startTime P w) m data

structure Live (x : Row) (n t : Nat) (p : Int) (b : Bool) (data : Load) : Prop where
  before : t<n
  mark : Rule30.run x t p=b
  original : Slot x n 0 data.pulses ⟨data.lo,!b⟩
  outside : ∃i,Pulse.Blank x i
  diagnostic : ∀d,Guard.trial x t p d p=d ∧
    (∀i,i≠p → Guard.trial x t p d i=Rule30.run x t i) ∧
    Placed (trial x t p d n) data.pulses ⟨data.lo,!d⟩

variable {x : Row} {n t k m : Nat} {p : Int} {b : Bool} {data : Load} {P w : Source}

theorem Live.causal (h : Live x n t p b data) (d : Bool) :
    Slot (trial x t p d n) 0 0 data.pulses ⟨data.lo,!d⟩ := by
  apply setup
  rw [show ray (trial x t p d n) 0=trial x t p d n by
    funext i;simp only [ray,Rule30.run,Int.natCast_zero,Int.sub_zero]]
  exact (h.diagnostic d).2.2

theorem Live.output {s : Program} {l : Bool}
    (h : Live x n t p b ⟨repeatGates s,l⟩) (a : s≠[]) (k : Nat) :
    let y := 84*s.length*k
    let j := 36*(s.length:Int)*↑k
    Regular x (n+84*s.length) ∧
    Shows x (n+y) j s (iteration s ⟨l,!b⟩ k) ∧
    read x (n+y) j=iteration s ⟨l,!b⟩ k ∧
    ∀d,let u := Rule30.run (Guard.trial x t p d) (n+y-t);
        (⟨u (j+8-↑(n+y:Nat)),u (j+16-↑(n+y:Nat))⟩:Reg)=iteration s ⟨l,!d⟩ k := by
  obtain ⟨w,z⟩ := h.original.gates (s:=s) a k
  simp only [Int.zero_add] at w z
  refine ⟨h.original.background a,z,w.readout,?_⟩
  intro d
  have e := ((h.causal d).gates (s:=s) a k).1.readout
  simp only [Nat.zero_add,Int.zero_add] at e
  have f (i : Int) : ray (trial x t p d n) (84*s.length*k) i=
      Rule30.run (Guard.trial x t p d) (n+84*s.length*k-t) (i-↑(n+84*s.length*k:Nat)) := by
    rw [ray,trial,Guard.probe,frame,←run_add,
      show n-t+84*s.length*k=n+84*s.length*k-t by have := h.before;omega]
    congr 1
    omega
  rw [read,f,f] at e
  exact e

theorem live (w : Source) (f : Reel.Mask) (j : Nat) (g : P[0]?=some true)
    (l : 0<m) (data : Load) :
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

def Projection (P w : Source) (f : Reel.Mask) (j m : Nat) (data : Load) :=
  let r := Pass.depth w
  let T := Guard.startTime P w
  let z := view (machine P w f j m data) (-(offset T m))
  ∀i,i≤Reel.limit w →
    Tap.observe P (view z (-Axle.edge P r (P.length+1))) r (Tap.position w j) w.length i=
      iterateSource CTS.next (Switch.source P w) (Code.elapsed (Switch.source P w) i)

theorem projection (h : w.length%2^(k+2)=2^k)
    (P : Source) (f : Reel.Mask) (j m : Nat) (data : Load) :
    Projection P w f j m data := by
  let D := Reel.echo P (Pass.depth w) f
  have r := keep (Meter.origin P w f j) (Guard.startTime P w) m data
  intro i a
  exact ((preserve (D:=D) r).same a).trans (Reel.through P f h a)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
