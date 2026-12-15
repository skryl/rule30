import Rule30.DoubleTapeQuadStream
import Rule30.TwoFiveTripleBlock

/-!
Four stationary return phases suffice to resume all three debits.
Each byte is consumed only once. The three kinds of byte have a
common physical duration, including the two distinct low-byte gates.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic
open Two.Feedback
open Five (Device)
open Five.Triple (Kind Flags)
open Five.Triple.Four (returned)
open Three.Loop (rim back rim_cost rim_back)
set_option Elab.async false

structure Byte where
  bits : List Bool
  width : bits.length=8

namespace Byte

def enter (p : Kind) (s : Five.State) :=
  p.packet ([2,3,1,0,0][s.val]!)
def pad : Kind → Nat
  | .initial => 0
  | .relay => 2
  | .high => 14
def device (u : Byte) (p : Kind) :=
  ((Device.map (enter p)).seq (p.scan u.bits)).seq (rim (pad p))
def loop (u : Byte) (p : Kind) : Loop where
  device := u.device p
  decode s := returned (back (pad p) s)

def output (u : Byte) (p : Kind) (q : State) := (p.flags q).next u.bits
def next (u : Byte) (p : Kind) (q : State) := (u.output p q).state
def issued (x : Row) := Recurrent.frame (port x 15) 10

theorem encodes (p : Kind) (q : State) : enter p (label q)=p.packet q := by
  rcases cases4 q with rfl|rfl|rfl|rfl <;> rfl

theorem cost (u : Byte) (p : Kind) : (u.device p).cost=80 := by
  rw [device,Device.cost_seq,Device.cost_seq,Device.cost_map,rim_cost]
  cases p with
  | initial => rw [Kind.scan,Five.Triple.duration_all,u.width,(Five.Triple.time 6).2];rfl
  | relay => rw [Kind.scan,Five.Triple.Four.duration_all _ (by rw [u.width];decide),u.width];rfl
  | high => rw [Kind.scan,Five.Triple.duration_all,u.width,(Five.Triple.high _).2];rfl

theorem period (u : Byte) (p : Kind) : (u.loop p).period=9170 := by
  change 3330+73*(u.device p).cost=_
  rw [cost]

theorem apply_loop (u : Byte) (p : Kind) (q : State) :
    (u.loop p).next q=u.next p q := by
  rw [Loop.next,loop]
  dsimp only
  rw [device,Device.apply_seq,Device.apply_seq,Device.apply_map,encodes,
    Kind.output _ _ _ (by rw [u.width];decide),rim_back]
  rfl

theorem valid (u : Byte) (p : Kind) (q : State) : (u.output p q).valid=true :=
  (p.flags q).lawful u.bits (by rw [u.width];decide)

theorem recovers (u : Byte) (p : Kind) (q : State) :
    Flags.decode (u.next p q)=u.output p q := Flags.inject _ (u.valid p q)

variable {x y : Row} {p : Kind} {u : Byte} {q : State}

theorem loaded (d : Down x ((u.loop p).make y)) (h : Mode x q) :
    (p.scan u.bits).Live (issued x)
      (Control.Dense.load (rim (pad p)).tape ((u.loop p).tail y)) (p.packet q) := by
  have a := Loop.released (p:=u.loop p) d h
  have b := (Device.Live.split (d:=(Device.map (enter p)).seq (p.scan u.bits))
    (e:=rim (pad p)) a).1
  have e := (Device.Live.split (d:=Device.map (enter p)) (e:=p.scan u.bits) b).2
  rw [Device.cost_map,Device.apply_map,encodes] at e
  exact e

structure Trace (u : Byte) (p : Kind) (x : Row) (q : State) : Prop where
  loop : (u.loop p).Trace x q
  input : p.source (issued x) 8=u.bits
  first : p.first (issued x) 8=(p.flags q).first u.bits
  second : p.second (issued x) 8=(p.flags q).second u.bits
  third : p.third (issued x) 8=(p.flags q).third u.bits
  station : Mode (run x 9170) (u.next p q)

theorem send (d : Down x ((u.loop p).make y)) (h : Mode x q) :
    u.Trace p x q ∧ Down (run x 9170) y ∧ Mode (run x 9170) (u.next p q) := by
  obtain ⟨a,b,t⟩ := Loop.send (p:=u.loop p) d h
  rw [period] at b t
  rw [apply_loop] at t
  have e := Kind.words (loaded (u:=u) (p:=p) d h)
  dsimp only at e
  rw [u.width] at e
  exact ⟨⟨a,e.1,e.2.1,e.2.2.1,e.2.2.2,t⟩,b,t⟩

theorem high (u : Byte) (q : State) :
    u.next .high q=if Five.PairLatch.value u.bits=0 then q else 3 := Flags.skip _ _

theorem relay (u : Byte) (q : State) :
    (u.next .relay q).val=3-(q.val-Five.PairLatch.value u.bits) :=
  Flags.shortage _ _ (by rw [u.width];decide)

theorem initial (u : Byte) :
    (u.next .initial 3).val=min (Five.PairLatch.value u.bits) 3 := by
  have a := Flags.shortage 3 u.bits (by rw [u.width];decide)
  change ((Flags.requests 3).next u.bits).state.val=_
  rw [a,show (3:State).val=3 by rfl]
  omega

end Byte
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic
