import Rule30.DoubleRelayKillPinMeet
import Rule30.TwoFiveLatchRotation

/-!
A nine-tick gap puts the rewritten output on exactly the same
clock, ray and stationary alarm as a 27-turn ordinary device.
The first ten turns of an ordinary device remain exposed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
open Two.Feedback Control Routing.Op
set_option Elab.async false

inductive Job where
  | direct (f : State → State)
  | rewrite (test : State → Bool) (d : Bool) (goal : Bool → State)

namespace Job
def delay := (Five.Device.keys [0,0,0,0,0,0]).seq Five.Latch.Once.delay
def normal (f : State → State) : Loop := ⟨(table f).device.seq delay⟩
def adjust (h : State → Bool) (d : Bool) (g : Bool → State) : Meet := ⟨h,9,d,g⟩
def make : Job → Row → Row
  | direct f => (normal f).make
  | rewrite h d g => (adjust h d g).make
def next : Job → State → State
  | direct f => f
  | rewrite h d g => (adjust h d g).next

def Early (x y : Row) (s : State) :=
  Five.Held (shift x (-308)) (Dense.load delay.tape (supply 566 y)) (encode s)
def Packet (x y : Row) (s : State) :=
  Five.Held (shift x (-410)) (supply 566 y) (encode s)
def Station (x y : Row) (s : State) := Down x y ∧ Mode x s

variable {p : Job} {x y z : Row} {s q : State} {n : Nat}
  {f : State → State} {h : State → Bool} {d b : Bool} {g : Bool → State}

theorem delayed (q : State) : delay.action q=q := by decide +revert +kernel
theorem cost (f : State → State) : (normal f).device.cost=27 := by
  rw [normal,Five.Device.cost_seq,table,Five.Device.cost_map];rfl

theorem preserve (p : Job) (l : Pins x n y) : Pins (p.make x) (7807+n) (p.make y) := by
  cases p with
  | direct f =>
    have a := (normal f).preserve l
    rw [Loop.period,cost] at a
    exact a
  | rewrite h d g => exact (adjust h d g).preserve l

theorem entered (l : Down x ((direct f).make y)) (m : Mode x s) :
    (table f).device.Live (port x 41) (Dense.load delay.tape (supply 566 y)) (label s) := by
  have a := Loop.released (p:=normal f) l m
  rw [Loop.drift,cost] at a
  exact Five.Device.Live.split (d:=(table f).device) (e:=delay) a |>.1

private theorem align (x : Row) (t c : Nat) :
    Five.Guarded.after x t c=shift (run x t) ((t:Int)-c) := by
  funext j
  rw [Five.Guarded.after,shift,Ruler.frame,shift]
  congr 1;omega

theorem initial (l : Down x ((direct f).make y)) (m : Mode x s) :
    Early (run x 663) y (f s) := by
  have a := (table f).device.run (entered l m)
  have e : (table f).device.action (label s)=encode (f s) := by
    rw [table,Five.Device.apply_map,unlabel]
  rw [show (table f).device.tape.length=10 from Five.Device.cost_map _,
    at533,Three.Cards.recurrent_after,Five.Guarded.after_after,e,align] at a
  exact a

theorem Early.raw (a : Early x y s) : x (-301)=Serial.symbol s := by
  have e : ∀ q : State, (Five.packet (encode q)).testBit 7=Serial.symbol q := by decide +kernel
  exact (a.data 7 (by decide)).symm.trans (e s)

theorem Early.switch (a : Early x y (pending b)) : Early (flip x) y (pending (!b)) := by
  constructor
  · intro j hj
    rw [shift,flip,Recurrent.toggle,if_neg (by omega)]
    exact a.base j hj
  intro j hj
  have v := a.data j hj
  rw [shift] at v
  rw [shift,flip,Recurrent.toggle,←v]
  have eq : ∀ (c : Bool) (j : Fin 8),
      (if (0+(j.val:Int)+ -308= -301) then !(Five.packet (encode (pending c))).testBit j.val
        else (Five.packet (encode (pending c))).testBit j.val)=
          (Five.packet (encode (pending (!c)))).testBit j.val := by decide +kernel
  exact (eq b ⟨j,hj⟩).symm

theorem Early.advance (a : Early x y s) : Packet (run x 221) y s := by
  have e := delay.run a
  rw [delayed,show delay.tape.length=17 by rfl] at e
  have v : Recurrent.frame (shift x (-308)) 17=shift (run x 221) (-410) := by
    funext i
    rw [Three.Cards.recurrent_after,align,shift]
    rw [show shift x (-308)=(fun j => x (j-308)) by rfl,Recurrent.translate,shift]
    congr 1;omega
  rwa [v] at e

theorem arrive (a : (adjust h d g).second.Trace z y b) :
    Packet (run z 195) y (g b) := by
  let p := (adjust h d g).second
  have c : p.device.cost=10 := Five.Device.cost_map _
  have w : p.drift=566 := by rw [Rewrite.Pass.drift,c,show p.distance=318 by rfl]
  have v : p.device.action (Rewrite.packet b)=encode (g b) := by
    have t : p.output b=g b := Rewrite.choose_output _ _ _ _
    rw [←t,Rewrite.Pass.output,encode_decode]
  have e : Five.Held (p.after z) (supply p.drift y)
      (p.device.action (Rewrite.packet b)) := a.answer
  rw [w,v,Rewrite.Pass.after,c,Rewrite.Pass.launch,Three.Cards.recurrent_after,
    Five.Guarded.after_after,align] at e
  have eq : shift (run (Rewrite.offset z p.distance) (65+13*10))
      (↑(65+13*10:Nat) - ↑(97+19*10:Nat):Int)=shift (run z 195) (-410) := by
    funext i
    rw [shift,shift,show Rewrite.offset z p.distance=(fun j => z (j-318)) by rfl,
      Recurrent.translate]
    congr 1;omega
  rwa [eq] at e

theorem sent (l : Down x (p.make y)) (m : Mode x s) : Packet (run x 884) y (p.next s) := by
  cases p with
  | direct f =>
    have a := (initial l m).advance
    rwa [←run_add] at a
  | rewrite h d g =>
    have a := arrive (h:=h) (d:=d) (g:=g) (Meet.sent (p:=adjust h d g) l m)
    rw [←run_add] at a
    exact a

theorem Packet.returned (a : Packet x y s) : Station (run x 6923) y s := by
  have w := Pent.send a
  dsimp only at w
  rw [align] at w
  have e : shift (run (shift x (-410)) (455+Quad.time 566))
      (↑(455+Quad.time 566:Nat)-↑(611+Quad.cells 566:Nat):Int)=run x 6923 := by
    funext i
    rw [shift,show shift x (-410)=(fun j => x (j-410)) by rfl,
      Recurrent.translate]
    apply congrArg (run x 6923)
    unfold Quad.time Quad.cells;omega
  rwa [e] at w

theorem Packet.flash (a : Packet x y s) : Flash.Seen 27 (run x 455) s := by
  apply Flash.seen (y:=y)
  have w := opening a
  have e : Five.Guarded.after (shift x (-410)) 455 611=
      Five.Guarded.after x 455 (455+Flash.drift 27) := by
    funext i
    rw [align,align,shift,shift,show shift x (-410)=(fun j => x (j-410)) by rfl,
      Recurrent.translate]
    congr 1;unfold Flash.drift;omega
  rw [e] at w
  exact w

theorem step (l : Down x (p.make y)) (m : Mode x s) : Station (run x 7807) y (p.next s) := by
  have r := (sent l m).returned
  rwa [←run_add] at r

end Job
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
