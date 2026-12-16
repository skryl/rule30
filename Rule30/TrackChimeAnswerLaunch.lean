import Rule30.TrackChimeAnswerGate

namespace Rule30.TrackChime.Answer
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)
open Steer.Duet (Send First read flight)
open Pulse137 (P M bank lead weight write valid Clear sig align R fits before after ender cap
  guard packed tailBits Terminal Lane Safe)

/-! The gate output steers every active block. Forcing the
single computed cell suffices even when both inputs are high. -/

open Steer.Duet (length bits)
def delay (p : Pair) (z : Bool) :=
  if z then if p.1 then 28 else 55 else if p.2 then 66 else 55
def addr (p : Pair) (z : Bool) :=
  if z then if p.1 then 162 else 152 else if p.2 then 153 else 152
def left (p : Pair) (z : Bool) := addr p z - (7+delay p z)
def place (p : Pair) (z : Bool) := Packet.evolve (code p z) (delay p z)

theorem count (p : Pair) (z : Bool) :
    addr p z=7+delay p z+left p z ∧
    left p z+length (!z)+2*delay p z≤266 ∧ delay p z≤66 ∧ 152≤addr p z ∧
    (28+addr p z)%137=(25*(7+delay p z))%137 := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> cases z <;> decide +kernel

theorem verified : ∀a b z : Bool,active (a,b)=true →
    ∀i : Fin (left (a,b) z+length (!z)),
      (place (a,b) z).testBit i.val=
        if i.val<left (a,b) z then Steer.base (↑i.val-↑(left (a,b) z))
        else (Steer.Duet.bits (!z)).testBit (i.val-left (a,b) z) := by decide +kernel

variable {x : Row} {j : Int} {p : Pair}

theorem Input.quiet (h : Input x j p) (z : Bool) (i : Int) (l : i<j+159) :
    event x j z i=Steer.wall 175 i := by
  rw [event,Crank.set,if_neg (by omega)]
  have q : run x 7 i=run (Steer.wall 0) 7 i := by
    apply light_cone
    intro k _ u
    rw [h.before _ (by omega),Steer.wall,Int.sub_zero]
  rw [q,Steer.run_wall]
  rfl

theorem Input.send (h : Input x j p) (a : active p=true) (z : Bool) :
    Send (run (event x j z) (delay p z)) (j+↑(addr p z)) (!z) := by
  obtain ⟨q,e,v,_,l⟩ := count p z
  have f := (h.update z).after (m:=left p z+length (!z)) (delay p z) e
  have g : ∀i : Fin (left p z+length (!z)),(place p z).testBit i.val=
      if i.val<left p z then Steer.base (↑i.val-↑(left p z))
      else (Steer.Duet.bits (!z)).testBit (i.val-left p z) := verified p.1 p.2 z a
  constructor
  · intro i u
    by_cases y : i<j+7+↑(delay p z)
    · have r : run (event x j z) (delay p z) i=run (Steer.wall 175) (delay p z) i :=
        light_cone (fun k _ _ => h.quiet z k (by omega))
      have := h.phase
      rw [r,Steer.run_wall]
      unfold Steer.wall Steer.base;congr 2;omega
    let k := (i-(j+7+↑(delay p z))).toNat
    have t : k<left p z ∧ j+7+↑(delay p z)+↑k=i := by unfold k;omega
    have w := f k (by omega)
    rw [t.2,←place,g ⟨k,by omega⟩,if_pos t.1] at w
    rw [←w,Steer.wall];congr 1;dsimp;omega
  intro i u
  have w := f (left p z+i) (by omega)
  rw [show j+7+↑(delay p z)+↑(left p z+i:Nat)=j+↑(addr p z)+↑i by omega,
    ←place,g ⟨left p z+i,by omega⟩,if_neg (by dsimp;omega)] at w
  simpa only [Nat.add_sub_cancel_left] using w

end Rule30.TrackChime.Answer
