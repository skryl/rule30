import Rule30.BobbinRelayRailTwentyThreeParallelFieldFenceCheck

/-!
Join all 49 elementary records of one command. Count pulses are
tracked from tick zero of the original orbit, so comparisons
across instruction boundaries are covered as well.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Fence
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k t r l m h : Nat} {u v z : Trace} {w p : List Bool} {a b c : Bool}

def reserve (op : Mode) (z : Bool) : Int :=
  if op=.down ∧ z=true then -480 else 0

theorem firstGuard (c a : Bool) :
    Guard (register c) (partialSum (c.toNat+a.toNat)) (first a) 14 0 := by
  cases c <;> cases a
  · exact first00
  · exact first01
  · exact first10
  exact first11

theorem secondGuard (c a b : Bool) :
    Guard (partialSum (c.toNat+a.toNat)) (total (c.toNat+a.toNat+b.toNat))
      (second b) 15 (-240) := by
  cases c <;> cases a <;> cases b <;>
    first | exact second00 | exact second01 | exact second10 | exact second11 |
      exact second20 | exact second21

theorem endGuard (c a b : Bool) (op : Mode) :
    Guard (total (c.toNat+a.toNat+b.toNat)) (register (Parallel.carry c a b))
      (tail op) (delay op (sum c a b)) (reserve op (sum c a b)-204) := by
  cases op <;> cases c <;> cases a <;> cases b <;>
    first | exact hold0 | exact hold1 | exact hold2 | exact hold3 |
      exact down0 | exact down1 | exact down2 | exact down3 |
      exact up0 | exact up1 | exact up2 | exact up3

theorem machine (c a b : Bool) (op : Mode) :
    Guard (register c) (register (Parallel.carry c a b)) (command a b op)
      (29+delay op (sum c a b)) (reserve op (sum c a b)) := by
  have d := spans a b
  have z : reserve op (sum c a b)≤0 := by unfold reserve;split <;> decide
  have p := Guard.allow (firstGuard c a) z
  have v := Guard.follow p (Guard.allow (secondGuard c a b) (by omega))
  exact Guard.follow v (Guard.allow (endGuard c a b op) (by rw [along];omega))

open Meter
variable (a b : Bits) (f : Meter.Program) (c : Bool)

theorem global (j : Nat) (l : Meter.Safe a b f c j) :
    Running (Meter.tape a b f c) (16+800*j) (45*j+Meter.value a b f c j) (carries c a b j) ∧
    drop (Meter.tape a b f c) (16+800*j)=Meter.supply a b f j := by
  induction j with
  | zero => exact Meter.launch a b f c
  | succ j ih =>
    obtain ⟨h,e⟩ := ih (fun _ w => l _ (by omega))
    have w := l j (by omega)
    unfold out at w
    have z := e.trans (Meter.unpack a b f j)
    have p := transfer (execute _ _ _ _) (by omega) h z (Meter.steady _ _ _ _)
    have g := endStock z
    rw [(shape _ _ _).2, Nat.add_assoc (45*j),balance w] at p
    rw [(shape _ _ _).2] at g
    rw [show 16+800*(j+1)=16+800*j+800 by omega,Meter.value,carries,
      show 45*(j+1)=45*j+45 by omega,Nat.add_assoc (45*j)]
    exact ⟨p,g⟩

theorem block (j : Nat) (l : Meter.Safe a b f c (j+1)) :
    Quiet (Meter.tape a b f c) (16+800*j) 800 := by
  obtain ⟨h,e⟩ := global a b f c j (fun _ z => l _ (by omega))
  have w := l j (by omega)
  unfold out at w
  have z := e.trans (Meter.unpack a b f j)
  have p := (machine _ _ _ _).quiet (by omega) h.pulses h.mark z (Meter.steady _ _ _ _) (by
    unfold credit reserve
    split
    · rename_i r;have := w r.1 r.2;omega
    omega)
  rw [(shape _ _ _).2] at p
  exact p

end Field.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
