import Rule30.DoubleTapePentStream
import Rule30.TwoFiveFourthDigit

/-!
Two binary digits per stationary payload. Entry 4 on the low pair
activates all four debits. The surviving borrow, if any, then takes
one of four distinct values until it reaches a nonzero higher pair.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic
open Two.Feedback
open Five (Device)
open Five.Fourth (Stage Flags packetCode flags)
abbrev value := Five.PairLatch.value
open Recurrent (frame)
set_option Elab.async false

structure Limb where
  a : Bool
  b : Bool
  deriving DecidableEq, Repr

def stage (low : Bool) : Stage := if low then 0 else 2
def enter (low : Bool) (s : Five.State) := packetCode (stage low) (label s)
def cross (low : Bool) (s : Five.State) :=
  packetCode (Five.Fourth.advance (stage low)) (Five.Fourth.decode (stage low) s)
def leave (low : Bool) (s : Five.State) :=
  encode (Five.Fourth.decode (Five.Fourth.advance (stage low)) s)

namespace Limb

def bits (u : Limb) := [u.a,u.b]
def mode (u : Limb) (low : Bool) (q : State) := Five.Fourth.next (stage low) q u.a
def next (u : Limb) (low : Bool) (q : State) := Five.Fourth.next (Five.Fourth.advance (stage low)) (u.mode low q) u.b
def device (u : Limb) (low : Bool) :=
  (Device.map (enter low)).seq ((Five.Fourth.raw (stage low) u.a).seq
    ((Device.map (cross low)).seq ((Five.Fourth.raw (Five.Fourth.advance (stage low)) u.b).seq
      (Device.map (leave low)))))
def loop (u : Limb) (low : Bool) : Loop := ⟨u.device low⟩

theorem cost (u : Limb) (low : Bool) : (u.device low).cost=40 := by
  simp only [device,Device.cost_seq,Device.cost_map,Five.Fourth.cost]

theorem period (u : Limb) (low : Bool) : (u.loop low).period=8756 := by
  change 5836+73*(u.device low).cost=_
  rw [cost]

theorem returns (u : Limb) (low : Bool) (q : State) :
    (u.loop low).next q=u.next low q := by
  simp only [loop,Loop.next,device,Device.apply_seq,Device.apply_map,enter,unlabel,leave,
    decode_encode]
  rfl

theorem outgoing (u : Limb) (low : Bool) (q : State) :
    flags 2 (u.next low q)=(flags (stage low) q).outgoing u.bits := by
  have b : Five.Fourth.advance (Five.Fourth.advance (stage low))=2 := by cases low <;> rfl
  have e := Five.Fourth.update (Five.Fourth.advance (stage low)) (u.mode low q) u.b
  rw [b,mode,Five.Fourth.update,←(Flags.append _ _ _).2.2.2.2] at e
  exact e

def failed (q : State) (v : Nat) : State :=
  if q.val≤v then 4 else
    if q=1 then 1 else if q=2 then (if v=0 then 1 else 3) else ⟨min v 4,by omega⟩

theorem initial (u : Limb) (q : State) : u.next true q=failed q (value u.bits) := by
  rcases u with ⟨a,b⟩
  decide +revert +kernel

theorem high (u : Limb) (q : State) :
    u.next false q=if value u.bits=0 then q else 4 := by
  rcases u with ⟨a,b⟩
  decide +revert +kernel

def start (x : Row) := frame (port x 41) 10
def later (x : Row) := frame (frame (start x) 5) 10

abbrev Tap := Stage → Row → Bool
def write (i : Fin 4) : Tap := fun p x => Five.Fourth.read p i x
def observed (low : Bool) (x : Row) (f : Tap) :=
  [f (stage low) (start x),f (Five.Fourth.advance (stage low)) (later x)]

variable {u : Limb} {low : Bool} {x y : Row} {q : State}

theorem active (a : Down x ((u.loop low).make y)) (h : Mode x q) :
    (∃ v, (Five.Fourth.raw (stage low) u.a).Live (start x) v (packetCode (stage low) q)) ∧
    (∃ w, (Five.Fourth.raw (Five.Fourth.advance (stage low)) u.b).Live (later x) w
      (packetCode (Five.Fourth.advance (stage low)) (u.mode low q))) := by
  have t := Loop.released (p:=u.loop low) a h
  change (u.device low).Live _ _ _ at t
  rw [device] at t
  have g := (Device.Live.split t).2
  rw [Device.cost_map,Device.apply_map,enter,unlabel] at g
  obtain ⟨k,m⟩ := Device.Live.split g
  have d := (Device.Live.split m).2
  rw [Device.cost_map,Device.apply_map,Five.Fourth.cost] at d
  exact ⟨⟨_,k⟩,⟨_,(Device.Live.split d).1⟩⟩

structure Trace (u : Limb) (low : Bool) (x : Row) (q : State) : Prop where
  payload : (u.loop low).Trace x q
  input : observed low x Five.Fourth.source=u.bits
  first : observed low x (write 0)=(flags (stage low) q).first u.bits
  second : observed low x (write 1)=(flags (stage low) q).second u.bits
  third : observed low x (write 2)=(flags (stage low) q).third u.bits
  fourth : observed low x (write 3)=(flags (stage low) q).fourth u.bits

theorem send (a : Down x ((u.loop low).make y)) (h : Mode x q) :
    u.Trace low x q ∧ Down (run x 8756) y ∧ Mode (run x 8756) (u.next low q) := by
  obtain ⟨r,l,g⟩ := Loop.send (p:=u.loop low) a h
  rw [period] at l g
  rw [returns] at g
  obtain ⟨⟨_,m⟩,⟨_,n⟩⟩ := active (u:=u) (low:=low) a h
  obtain ⟨d,c,v,z,i⟩ := Five.Fourth.digit m
  obtain ⟨e,k,j,o,t⟩ := Five.Fourth.digit n
  have nextBit : flags (Five.Fourth.advance (stage low)) (u.mode low q)=
      (flags (stage low) q).outgoing [u.a] := Five.Fourth.update _ _ _
  refine ⟨⟨r,?_,?_,?_,?_,?_⟩,l,g⟩ <;>
    simp only [observed,write,d,e,t,o,j,k,i,z,v,c,nextBit,bits,Flags.outgoing,Flags.first,
      Flags.second,Flags.third,Flags.fourth,Five.Tandem.subtract,Five.PairLatch.terminal,Five.PairLatch.chain,Five.Tandem.take]

end Limb
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic
