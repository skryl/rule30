import Rule30.CopperGuardConeWarning
import Rule30.DoubleRelayBobbinTrackClosing
/-!
At the last high, the remaining raw tape has nine commands after
the send. Even allowing every possible westbound relay, a signal
from any of its first eight tap ranks cannot reach a fixed station
by the start of the final command except inside a finite horizon.
-/
namespace Rule30.Copper.GuardCone
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age elapsed)
open Queue.Flare.Focus.Path (state live)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Timing (ten ten_body)
open Queue.Binary (body)
variable {c : Clock} {a i : Int} {d j n : Nat} {P w : Word}

theorem lastBit (P : Word) :
    (iterateSource CTS.next (pulse P) 9).tape=[false] := by rfl

theorem pulseLive (hp : 0<P.length)
    (g : state (Shape.table P) w j=pulse P) :
    Ends (CTS.initial (Shape.table P) w) (j+10) :=
  (pulse_ends hp).earlier (j:=j) g (by decide)

theorem pulsePaths (hp : 0<P.length)
    (g : state (Shape.table P) w j=pulse P) (e : c.E=age 0 w) :
    c.E+elapsed (Shape.table P) w j=2^j*2053 ∧
    c.E+elapsed (Shape.table P) w (j+9)=2^j*3584 := by
  have u := pulseLive hp g
  have a := (Queue.Binary.reaches e (show live (Shape.table P) w j from
    fun k h z => by have := (u k).mp z;omega)).2.1
  have b := (Queue.Binary.reaches e (show live (Shape.table P) w (j+9) from
    fun k h z => by have := (u k).mp z;omega)).2.1
  rw [g,age,show (pulse P).tape=ten from rfl,ten_body] at a
  have r : (state (Shape.table P) w (j+9)).tape=[false] := by
    rw [state,DoubleRelay.Bobbin.Code.plus]
    change (iterateSource CTS.next (state (Shape.table P) w j) 9).tape=_
    rw [g,lastBit]
  rw [r,age,Nat.pow_add,Nat.mul_assoc] at b
  exact ⟨a,b⟩

theorem West.pulse (h : West c.x a d) (hp : 0<P.length)
    (g : state (Shape.table P) w j=pulse P) (e : c.E=age 0 w)
    {r t extra : Nat} (b : r≤j+8)
    (u : c.P*elapsed (Shape.table P) w j+t≤c.P*elapsed (Shape.table P) w (j+9)+extra)
    {x y : Row} (l : ∀k<spot c r (elapsed (Shape.table P) w j),x k=y k)
    (q : run x t i≠run y t i) :
    10*(c.P*2^j)≤budget c a d i+extra := by
  have v := h.departure (c:=c) r (elapsed (Shape.table P) w j)
  have z : spot c r (elapsed (Shape.table P) w j)≤i+↑t :=
    Int.le_of_not_gt (fun f => q (light_cone fun k _ y => l k (by omega)))
  have s := Nat.mul_le_mul_left c.P (Nat.pow_le_pow_right (by decide : 0<2) b)
  rw [Nat.pow_add,←Nat.mul_assoc] at s
  obtain ⟨g₀,g₉⟩ := pulsePaths hp g e
  have y₀ := congrArg (c.P*·) g₀
  have y₉ := congrArg (c.P*·) g₉
  dsimp only at y₀ y₉
  rw [Nat.mul_add,←Nat.mul_assoc] at y₀ y₉
  unfold budget room at *
  omega

end Rule30.Copper.GuardCone
