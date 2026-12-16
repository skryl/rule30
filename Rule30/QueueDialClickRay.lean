import Rule30.QueueDialClickShift

/-! All four starting offsets precede the first high on the reference ray. Seven ticks suffice for an XOR, with the second offset in the range two through five. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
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

open Tower.Sentry.Canal hiding start
open Solo.Gate (port entry)
open Center.Reverse (word)
open Flare.Focus (aged location)
set_option Elab.async false

structure Device extends Test where
  b : Bool
  c : Bool
  mask : Word

namespace Device
variable (a : Device)

def rail := raw (program a.P)++input a.mask
def ref := Factor.clock a.rail
def index := a.k+1
def period := a.ref.P
def level := Flare.Focus.orderOf a.rail
def scale := 2*a.U
def rank := a.ref.tap a.index
def half := a.period*2^a.index
def edge := ((-a.rank+1).toNat)/2
def ray (t : Nat) := frame a.ref.x t a.rank
def localRay (r : Nat) := a.ray (a.edge+r)
def second := chose a.localRay
def offset := a.edge-8+a.b.toNat+a.second*a.c.toNat
def warm := a.half-a.offset
def verdict := a.b ^^ a.c
def active := 14≤a.k ∧ a.Valid ∧ vote a.x=a.verdict

theorem rankBound : a.rank+↑a.index<0 := Factor.room ..
theorem far (h : a.active) : 8≤a.edge := by
  have y := a.rankBound
  have g := h.1
  unfold index at y
  unfold edge;omega

theorem upper : a.edge≤a.half := by
  have y : Center.Edge a.ref.x 0 := (Factor.train a.rail).start
  have z := (a.ref.change a.index).1
  have g : a.rank<0 := by have := a.rankBound;omega
  have f : frame a.ref.x a.half a.rank≠a.ref.x a.rank := z
  rw [frame,y.2 a.rank g] at f
  have p : ¬a.rank+↑a.half<0-↑a.half := fun l => f ((y.after _).2 _ l)
  unfold edge;omega

theorem blank (t : Nat) (p : t<a.edge) : a.ray t=false := by
  have y : Center.Edge a.ref.x 0 := (Factor.train a.rail).start
  exact (y.after t).2 _ (by unfold edge at p;omega)

theorem limits : 2≤a.second ∧ a.second≤5 := Click.limits _
theorem before (h : a.active) : a.offset<a.edge := by
  have y := a.limits
  have e := a.far h
  unfold offset
  cases a.c <;> cases a.b <;> simp <;> omega

theorem clean (h : a.active) : a.ray a.offset=false := a.blank _ (a.before h)

theorem contact (h : a.active) : Good a.localRay := by
  have y : Center.Edge a.ref.x 0 := (Factor.train a.rail).start
  obtain ⟨j,e,d⟩ : ∃j : Nat,j≤1 ∧ a.rank+↑a.edge=0-↑a.edge+↑j := by
    refine ⟨(a.rank+↑a.edge+↑a.edge).toNat,?_⟩
    have := a.rankBound
    unfold edge;omega
  have z := action _ _ (mature _ y _ (a.far h)) j e
  have s : a.localRay=(fun t => frame (run a.ref.x a.edge) t (0-↑a.edge+↑j)) := by
    funext t
    rw [localRay,ray,frame,frame,run_add,←d]
    congr 1;omega
  rw [s];exact z

theorem xorGate (h : a.active) : a.ray (a.offset+7)=a.verdict := by
  have t := a.far h
  have l := a.limits
  obtain ⟨y,d,f⟩ := a.contact h
  change a.ray (a.edge+0)=true at y
  change a.ray (a.edge+(a.second-1))=true at d
  change a.ray (a.edge+a.second)=false at f
  rw [offset,verdict]
  cases a.b <;> cases a.c <;> simp only [Bool.toNat_true,Bool.toNat_false,
    Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,Nat.mul_zero,Nat.mul_one]
  · exact a.blank _ (by omega)
  · rw [←d];congr 1;omega
  · rw [←y];congr 1;omega
  rw [←f];congr 1;omega

end Device

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Click
