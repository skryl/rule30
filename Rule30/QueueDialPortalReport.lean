import Rule30.QueueDialPortalTime

/-! The sole controlling cell is the actual voltage of the generated record. A one-bit diagnostic at that contact reverses every outcome. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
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
open ForwardLoom.B67.Parity (pair leaves tile stride)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "pulse" => ForwardLoom.B67.Parity.Pulse
local notation "fits" => ForwardLoom.B67.Parity.Fits
local notation "encode" => ForwardLoom.B67.Parity.code
local notation "zeros" => Track.Z


namespace Test
variable (a : Test)

private theorem witness (h : a.Valid) :
    ∃v,a.board.epoch+a.board.u=age a.board.j v ∧ v.headD true=a.tape.headD true := by
  obtain ⟨v,w⟩ := Tempo.code (Binary.body a.tape+2*(a.U*a.k+a.turns))
  refine ⟨v,?_,?_⟩
  · rw [a.scheduled h,←Nat.add_assoc,show a.board.epoch=a.epoch from rfl,a.present h,
      show a.board.j=a.k from rfl,stamp,age,age,dwell,w,←Nat.mul_add,←Nat.mul_add]
    apply congrArg (fun t => 2^a.k*t)
    omega
  have d (u : Word) : (u.headD true).toNat+Binary.body u%2=1 := by
    cases u with
    | nil => rfl
    | cons b u => cases b <;> simp [Binary.body] <;> omega
  have f := d v
  have y := d a.tape
  generalize v.headD true=b at *
  generalize a.tape.headD true=c at *
  cases b <;> cases c <;> simp only [Bool.toNat_true,Bool.toNat_false] at * <;> first | rfl | omega

theorem ready (h : a.Valid) : QueueVeto.FuseTrack.Ready a.board.seed a.board.ticks := by
  obtain ⟨v,d,_⟩ := a.witness h
  exact a.board.gap h.1 v d

theorem value (h : a.Valid) : a.voltage=vote a.x := by
  obtain ⟨v,d,y⟩ := a.witness h
  obtain ⟨w,z⟩ := List.head?_eq_some_iff.mp h.2
  have f : a.voltage=a.tape.headD true := (a.board.contact v d).trans y
  rw [f,z];rfl

def hears := ∃t,QueueVeto.FuseLine.pulse a.board.seed 0 t
def due := QueueVeto.FuseTrack.date a.board.ticks
def edited := QueueVeto.FuseTrack.altered a.board.seed a.board.ticks

theorem yes (h : a.Valid) (p : vote a.x=true) :
    QueueVeto.FuseLine.First a.board.seed 0 a.due ∧ ∀t,¬Duplex.trip a.edited t := by
  have y := (a.value h).trans p
  exact ⟨(QueueVeto.FuseTrack.report (a.ready h) y).1,Duplex.reset (a.ready h) y⟩

theorem no (h : a.Valid) (p : vote a.x=false) :
    (∀t,¬QueueVeto.FuseLine.pulse a.board.seed 0 t) ∧
    Duplex.trip a.edited a.due ∧ ∀t<a.due,¬Duplex.trip a.edited t := by
  have y := (a.value h).trans p
  exact ⟨QueueVeto.FuseTrack.silent (a.ready h) y,Duplex.set (a.ready h) y⟩

theorem physical (h : a.Valid) : a.hears ↔ vote a.x=true := by
  cases e : vote a.x
  · exact iff_of_false (fun ⟨t,f⟩ => (a.no h e).1 t f) (by decide)
  exact iff_of_true ⟨_,(a.yes h e).1.1⟩ rfl

end Test

def test (P : Word) (m h j : Nat) (w v : Word) (i : Nat) : Test :=
  ⟨P,gated m h j w v,w,rank P m h j w.length v i⟩

theorem usable {P w v : Word} {m j h i : Nat} (p : pulse P m j) (g : fits m h w.length)
    (z : w.length%2=0) (a : v[i]?=some true) :
    (test P m h j w v i).Valid := ⟨large ..,reads p g z a⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portal
