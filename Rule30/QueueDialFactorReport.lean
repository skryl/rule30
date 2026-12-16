import Rule30.QueueDialFactorCode

/-! At a fixed label width all contacts share a physical site and a whole western half-line. A one-bit change reverses the stationary report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open Portal (Test)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "FT" => QueueVeto.FuseTrack.Trial


namespace Device
variable (a : Device)

def hears := ∃t,QueueVeto.FuseLine.pulse a.seed 0 t
def due := QueueVeto.FuseTrack.date a.ticks
def edited := QueueVeto.FuseTrack.altered a.seed a.ticks

theorem yes (h : a.Valid) (e : a.x.length%2=0) (p : vote a.x=true) :
    QueueVeto.FuseLine.First a.seed 0 a.due ∧ ∀t,¬Duplex.trip a.edited t := by
  have y := (a.value e).trans p
  exact ⟨(QueueVeto.FuseTrack.report (a.ready h.1 e) y).1,Duplex.reset (a.ready h.1 e) y⟩

theorem no (h : a.Valid) (e : a.x.length%2=0) (p : vote a.x=false) :
    (∀t,¬QueueVeto.FuseLine.pulse a.seed 0 t) ∧
    Duplex.trip a.edited a.due ∧ ∀t<a.due,¬Duplex.trip a.edited t := by
  have y := (a.value e).trans p
  exact ⟨QueueVeto.FuseTrack.silent (a.ready h.1 e) y,Duplex.set (a.ready h.1 e) y⟩

theorem physical (h : a.Valid) (e : a.x.length%2=0) :
    a.hears ↔ vote a.x=true := by
  cases u : vote a.x
  · exact iff_of_false (fun ⟨t,f⟩ => (a.no h e u).1 t f) (by decide)
  exact iff_of_true ⟨_,(a.yes h e u).1.1⟩ rfl

theorem last : a.seed (stop a)=true := by
  have z := a.address
  rw [a.first _ (by unfold stop d at *;omega)]
  rw [Clock.fixed _ _ _ (by change (1:Int)≤_;unfold stop;omega)]
  change HeadSplit.header a.rail.length (Watched.pack a.rail) _=_
  rw [HeadSplit.header,if_pos (by unfold stop;omega)]

theorem width (b : Device) (p : a.P=b.P) (v : a.W.length=b.W.length) :
    a.rail.length=b.rail.length := by
  simp only [rail,List.length_append,p,Weave.length,v]

theorem sameTime (b : Device) (p : a.P=b.P) (v : a.W.length=b.W.length)
    (e : a.x.length=b.x.length) (r : a.k=b.k) (f : a.U=b.U) :
    a.ticks=b.ticks := by
  have d : a.degree=b.degree := by rw [degree,degree,Flare.Focus.orderOf,Flare.Focus.orderOf,a.width b p v]
  rw [ticks,ticks,a.stride,b.stride,size,size,quota,quota,d,e,r,f]

theorem agreement (b : Device) (g : a.ticks=b.ticks) (i : Int) (l : i<a.site) :
    run a.seed a.ticks i=run b.seed b.ticks i := by
  have h : a.site=b.site := by rw [site,site,g]
  rw [a.base _ l,b.base _ (by omega),h]

theorem recover (b : Device) (l : a.rail.length=b.rail.length) (h : a.seed=b.seed) :
    a.rail=b.rail := by
  have t : stop a=stop b := by
    rcases Int.lt_trichotomy (stop a) (stop b) with y|y|y
    · have g := top a _ y;rw [h,b.last] at g;contradiction
    · exact y
    have g := top b _ y;rw [←h,a.last] at g;contradiction
  have u : a.d=b.d := by unfold stop at t;unfold d;omega
  apply List.ext_getElem l
  intro i j k
  rw [←a.literal i j,←b.literal i k,h,u]

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Factor
