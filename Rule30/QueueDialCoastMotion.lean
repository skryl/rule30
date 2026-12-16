import Rule30.QueueDialCoastPath

/-! On each failed round the observer pauses eastward motion for one tick. After a successful round it stays on the acquired moving ray. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Gauge (rail root)
local notation "H" => Gauge.front
local notation "W" => Gauge.rear
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
def drift (h k s : Nat) := min k (s/(8*h))

theorem progress (h k t u : Nat) (z : 0<h) (l : t≤u) (r : u≤t+1) :
    drift h k t≤drift h k u ∧ drift h k u≤drift h k t+1 := by
  have y : 0<8*h := by omega
  have f (a b : Nat) (e : a≤b) : a/(8*h)≤b/(8*h) :=
    (Nat.le_div_iff_mul_le y).mpr (Nat.le_trans (Nat.div_mul_le_self ..) e)
  have a := f t u l
  have b := f u (t+8*h) (by omega)
  rw [Nat.add_div_right t y] at b
  unfold drift;omega

theorem pair (h k j : Nat) (z : 0<h) (l : j≤k) :
    drift h k (early h j)=j ∧ drift h k (late h j)=j := by
  have y : 0<8*h := by omega
  rw [drift,drift,late,early,Nat.add_assoc,Nat.mul_add_div y,Nat.mul_add_div y,
    Nat.div_eq_of_lt (show 4*h<8*h by omega),
    Nat.div_eq_of_lt (show 4*h+2*h<8*h by omega)]
  omega

theorem finish (h k : Nat) (l : k<4*h) : 8*h*(k+1)≤extra h := by
  have y := Nat.mul_le_mul_left (8*h) (show k+1≤4*h by omega)
  rw [Nat.mul_mul_mul_comm] at y
  unfold extra;omega

theorem ticks (h k : Nat) (l : k<4*h) :
    early h k<late h k ∧ late h k<extra h := by
  have y := finish h k l
  rw [Nat.mul_succ] at y
  unfold late early;omega

theorem parked (h k s : Nat) (l : k<4*h) (r : extra h≤s) : drift h k s=k := by
  have y := finish h k l
  have e : k≤s/(8*h) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0<8*h),Nat.mul_comm]
    rw [Nat.mul_succ] at y;omega
  exact Nat.min_eq_left e

variable (p : CTS.Program) (w : Word)
def segment (n t : Nat) :=
  entry p w n-↑(drift (H p w n) (stops p w n) (t-stamp p w n))

theorem unitStep (n t : Nat) :
    segment p w n (t+1)=segment p w n t ∨ segment p w n (t+1)=segment p w n t-1 := by
  have y := progress (H p w n) (stops p w n) (t-stamp p w n) (t+1-stamp p w n)
    (width ..) (by omega) (by omega)
  unfold segment;omega

theorem opened (n t : Nat) (l : t≤stamp p w n) : segment p w n t=entry p w n := by
  simp [segment,Nat.sub_eq_zero_of_le l,drift]

theorem closed (n t : Nat) (live : flow p w n≠[])
    (l : stamp p w n+extra (H p w n)≤t) :
    segment p w n t=entry p w (n+1) := by
  have g : w≠[] := Gauge.prior p w n live 0 (Nat.zero_le _)
  rw [segment,parked _ _ _ (fits p w n g) (by omega),stop,entry]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coast
