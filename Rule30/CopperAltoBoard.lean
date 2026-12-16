import Rule30.CopperAltoRay
import Rule30.RayPeriod

/-! The program header and input are literal contiguous cells starting at site 12. There is no dependency on the written pulse stream in the launch age or program header. -/
namespace Rule30.Copper.Alto
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}
open HiddenTile.Holly (Held width data batch)
open HiddenTile.Holly.Home.Nine (place placed)
open Routing.Op (LeftEq)
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

variable (p : CTS.Program) (w : Word)

def board (u : Nat → Bool) : Row := fun j =>
  if j<12 then seed u j else ((Queue.data p++w)[(j-12).toNat]?).getD false

theorem western (u : Nat → Bool) : ready (board p w u) u (Meter.slot 0) := by
  constructor
  · intro j hj
    rw [board,if_pos (by omega)]
    exact (begins u).base _ hj
  intro j hj
  have l : HiddenTile.Holly.width (Meter.phase (Meter.slot 0))≤11 := by decide
  rw [board,if_pos (by omega)]
  exact (begins u).word j hj

theorem eastern (u : Nat → Bool) (i : Nat) (e : i<(Queue.data p++w).length) :
    board p w u (12+↑i)=(Queue.data p++w)[i] := by
  rw [board,if_neg (by omega),show ((12:Int)+↑i-12).toNat=i by omega,List.getElem?_eq_getElem e]
  rfl

def size := 1+((Queue.data p).length+w.length)

theorem beyond (u : Nat → Bool) (i : Int) (e : 11+↑(size p w)≤i) :
    board p w u i=false := by
  unfold size at e
  rw [board,if_neg (by omega),List.getElem?_eq_none (by rw [List.length_append];omega)]
  rfl

theorem power (g : Meter.wide p) :
    (Solo.plate p w).P=2^((Solo.pack w).length+1+((Queue.data p).length+4)) := by
  rw [Solo.period,Solo.scale]
  change 2^((Solo.pack w).length+1)*(2*2^((Queue.data p).length+2-3)*2^4)=_
  rw [←Nat.pow_succ',←Nat.pow_add,←Nat.pow_add]
  unfold Meter.wide at g
  congr 1
  omega

theorem stable (g : Meter.wide p) (u : Nat → Bool) (i : Int) (l : 11≤i) :
    Ruler.frame (board p w u) (Solo.plate p w).P i=board p w u i := by
  rw [power _ _ g]
  let r := (size p w+1)/2
  let t := (Solo.pack w).length+1+((Queue.data p).length+4)
  have q : r≤t-r := by
    unfold t r size
    rw [Solo.pack,List.length_append,List.length_cons]
    omega
  have z := RayPeriod.blank (beyond p w u) r (t-r)
    (Nat.lt_of_le_of_lt q Nat.lt_two_pow_self) 0 i (by unfold r;omega)
  rw [Nat.zero_add,Nat.sub_add_cancel (by omega : r≤t),Ruler.origin] at z
  exact z

structure Supply where
  bits : Nat → Bool
  delays : Nat → Nat
  spaces : spaced bits delays

def carrier (g : Meter.wide p) (s : Supply) : Carrier where
  row := board p w s.bits
  bits := s.bits
  delays := s.delays
  period := (Solo.plate p w).P
  ground := western p w s.bits
  spaces := s.spaces
  positive := (Solo.plate p w).e.positive _
  aligned := by
    rw [Solo.period]
    exact Nat.dvd_mul_left_of_dvd (Meter.divides g) _
  stable := stable p w g s.bits

theorem loaded (g : Meter.wide p) (s : Supply) : (carrier p w g s).clock.Enabled p := by
  let c := carrier p w g s
  have a : Ruler.frame c.clock.x (c.clock.P-1)=Ruler.frame c.row c.period := by
    change Ruler.frame (Ruler.frame c.row 1) (c.period-1)=_
    rw [←Ruler.add,show 1+(c.period-1)=c.period by have := c.positive;omega]
  change (List.ofFn fun i : Fin (Queue.data p).length =>
    Ruler.frame c.clock.x (c.clock.P-1) (11+1+↑i.val))=Queue.data p
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i l h
  rw [List.getElem_ofFn]
  change Ruler.frame c.clock.x (c.clock.P-1) (12+↑i)=_
  rw [a,c.stable _ (by omega)]
  exact (eastern p w s.bits i (by rw [List.length_append];omega)).trans (List.getElem_append_left h)

end Rule30.Copper.Alto
