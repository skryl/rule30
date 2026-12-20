import Rule30.Accumulator
import Rule30.LampStopCarrier29Write

/-! Western odometer under the same clock. Every input position is free except the five fixed preparation cells. -/
namespace Rule30.LampStop.Carrier29.Meter
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048
open Arithmetic

def drive (t : Nat) : Arithmetic.Signal :=
  ((clock t).bit,(clock t).opened)

def turn : Nat → Transform
  | 0 => id
  | t+1 => fun u => act (drive t) (turn t u)

theorem lawful (t : Nat) : Unitriangular (turn t) := by
  induction t with
  | zero => exact fun _ _ _ _ => rfl
  | succ t ih => exact ih.comp (Arithmetic.control _)

theorem laps (n t : Nat) (u : Arithmetic.Tape) :
    turn (29*n+t) u=turn t (turn (29*n) u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : drive (29*n+t)=drive t := by
      unfold drive
      rw [clock_congr (t:=29*n+t) (u:=t) (by omega)]
    rw [←Nat.add_assoc]
    change Arithmetic.act (drive (29*n+t)) (turn (29*n+t) u)=_
    rw [e,ih]
    rfl

def seed : Arithmetic.Tape := fun i => decide (i=0)
def mask : Transform := fun v i => v i ^^ seed i

theorem invert (v : Arithmetic.Tape) : mask (mask v)=v := by
  funext i
  simp [mask,Bool.xor_assoc]

theorem honest : Unitriangular mask := by
  intro u v i _
  unfold mask
  cases u i <;> cases v i <;> cases seed i <;> rfl

theorem moving (t : Nat) : Accumulator.Front (turn t seed) (2*t) := by
  induction t with
  | zero => exact ⟨rfl,fun i l => decide_eq_false (by omega)⟩
  | succ t ih =>
    rw [turn,show 2*(t+1)=2*t+2 by omega]
    exact ih.next _

def counter : Transform := fun u => mask (turn 29 (mask u))

theorem return_map (k : Nat) :
    Arithmetic.iterate counter k Odometer.blank=mask (turn (29*k) seed) := by
  induction k with
  | zero =>
    funext i
    change false=(seed i ^^ seed i)
    simp
  | succ k ih =>
    rw [Arithmetic.iterate]
    change counter (Arithmetic.iterate counter k Odometer.blank)=_
    rw [counter,ih,invert,Nat.mul_succ,laps]

def meter : Odometer.Clock where
  step := counter
  lawful := by
    unfold counter
    exact (honest.comp (lawful 29)).comp honest
  bound := fun i => 2*(29*2^i)
  live := by
    intro i
    have p := Nat.two_pow_pos i
    rw [return_map,mask,(moving (29*2^i)).1,seed,decide_eq_false (by omega)]
    rfl

def tap (i : Nat) := meter.tap i

theorem extent (i : Nat) : i≤tap i ∧ tap i≤58*2^i := by
  have e : meter.tap i≤2*(29*2^i) := meter.bounded i
  rw [tap]
  refine ⟨?_,by omega⟩
  clear e
  induction i with
  | zero => omega
  | succ i ih => have := meter.grows i; omega

theorem state (k : Nat) : mask (meter.state k)=turn (29*k) seed := by
  change mask (Arithmetic.iterate counter k Odometer.blank)=_
  rw [return_map,invert]

theorem upper (i k : Nat) :
    Agree (tap i) (turn (29*(2^i*k)) seed) seed ∧
    turn (29*(2^i*k)) seed (tap i)=(seed (tap i) ^^ decide (k%2=1)) := by
  induction k with
  | zero => simp [turn,Agree]
  | succ k ih =>
    have a := meter.same honest (2^i*k) i
    have b := meter.flip honest (2^i*k) i
    rw [Odometer.Clock.sample,Odometer.Clock.sample,state,state] at b
    rw [state,state] at a
    simp only [tap] at ih ⊢
    rw [Nat.mul_succ,b,ih.2]
    refine ⟨fun j l => (a j l).trans (ih.1 j l),?_⟩
    have h : decide ((k+1)%2=1)=(!decide (k%2=1)) := by
      by_cases g : k%2=1
      · simp [g,show (k+1)%2≠1 by omega]
      simp [g,show (k+1)%2=1 by omega]
    rw [h]
    cases seed (meter.tap i) <;> simp

def strip (x : Row) (n : Nat) : Arithmetic.Tape := fun i => x (-↑(n+i:Nat))

end Rule30.LampStop.Carrier29.Meter
