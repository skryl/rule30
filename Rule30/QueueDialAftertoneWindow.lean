import Rule30.QueueDialAftertoneTwin

/-! Both opposite trains occur strictly in the same live command, including their last samples. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aftertone
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed

local notation "beginAt" => Quadrant.instant
local notation "dateAt" => Quadrant.beat
local notation "pointAt" => Quadrant.point
local notation "slots" => Quadrant.count


variable (p : CTS.Program) (w : Word) (n d : Nat)

theorem room (m : Nat) (f : m<slots n) (h : d≤slots n) :
    Quadrant.interval p w n (Quadrant.pick p w n m)+strides n d<Quadrant.span n := by
  have z := (Quadrant.limits p w n m).2
  have l := Quadrant.many n
  have y : strides n d=slots n*(286*d) := by
    rw [strides,Nat.pow_succ,Quadrant.count,Nat.mul_assoc]
    congr 1;omega
  rw [Quadrant.formula,y,Quadrant.span,←Nat.mul_add]
  apply Nat.mul_lt_mul_of_pos_left _ l
  cases Bearing.bias (meter p w) n <;> simp <;> omega

theorem inside (live : flow p w n≠[]) (m : Nat) (f : m<slots n) (h : d≤slots n) :
    dateAt p w n m+offset p w n d<beginAt p w (n+1) := by
  have u := Quadrant.increase p w n live
  have r := room p w n d m f h
  rw [Quadrant.beat,Quadrant.atTime,Quadrant.delay,offset,Quadrant.instant,Quadrant.instant,
    Nat.add_assoc,←Nat.mul_add,Nat.add_assoc,←Nat.mul_add]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) (meter p w).positive) _

theorem shifted (odd : d%2=1) (m : Nat) :
    Rightmost (run (bed p w) (dateAt p w n m+offset p w n d))
       (fun i => run (bed p w) (dateAt p w n m) (i-↑(offset p w n d)))
       (pointAt p w n m+↑(offset p w n d)) := by
  let t := dateAt p w n m
  let s := offset p w n d
  have pos : 0<t := by
    have z := Quadrant.ahead p w n m
    unfold t;omega
  have u := twin p w n d odd t pos
  change Rightmost _ _ (Bearing.ray p w n+↑t+↑s)
  constructor
  · change _≠run (bed p w) t (Bearing.ray p w n+↑t+↑s-↑s)
    rw [Int.add_sub_cancel,Int.add_assoc,←Int.natCast_add]
    exact u.1
  intro i l
  have g := u.2 (i-↑(t+s:Nat)) (by omega)
  rw [frame,frame,Int.sub_add_cancel,show i-↑(t+s:Nat)+↑t=i-↑s by omega] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Aftertone
