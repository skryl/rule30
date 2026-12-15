import Rule30.CompassDuoAlarm

/-!
The virtual Axle charge is represented by a reversed triple
displacement. The first survey comparison initializes that relation.
It persists through the second capture leg, where both reach zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

open Axle (Back)
open ForwardLocal (Home Steps)
open Queue (budget)
open ForwardRhythm (width Read Hit)
open ForwardBounce (Desk)

variable {x y v : Int} {t u d n : Nat} {a : Desk} {e : Hit}

theorem reverse (h : Home v t x u) : Home (-3*v) t (-3*x) u := by
  induction h with
  | stop => rw [Int.mul_zero];exact .stop
  | tick h _ ih =>
    refine .tick (by omega) ?_
    rwa [Int.mul_add] at ih

theorem parallel (h : Steps v x t y) : Steps (-3*v) (-3*x) t (-3*y) := by
  induction h with
  | stop => exact .stop
  | tick _ ih =>
    apply Steps.tick
    rwa [Int.mul_add] at ih

theorem synchronize (h : Read d a (width d n) e) (g : Steps (-36) 0 (budget d e.long) x) :
    Steps 105 (3*width d n) (budget d e.long) (-3*x) := by
  have k := g.exact
  have j := (lengths h).1
  rw [show -3*x=3*width d n+105*↑(budget d e.long) by omega]
  exact ForwardLocal.steps ..

theorem captureSpeed (v x : Int) (i : Nat) :
    Axle.move (-3*x) (-3*v) i= -3*Axle.move x v i := by
  rw [Axle.move,Axle.move,Int.mul_add,Int.mul_assoc]

theorem captureBack (m : Back (Axle.move x v t) 1 u) :
    Home 3 0 (Axle.move (-3*x) (-3*v) t) u := by
  rw [captureSpeed]
  exact reverse m

theorem touch (m : Home v t x u) {w : Nat} (g : t≤w) (j : w<u) :
    x+v*((w:Int)-t)≠0 := by
  induction m with
  | stop => omega
  | @tick t x u h _ ih =>
    by_cases r : t=w
    · simpa [r] using h
    have k := ih (by omega) j
    rw [Int.ofNat_succ,show (w:Int)-(↑t+1)=w-t-1 by omega,Int.mul_sub,Int.mul_one] at k
    omega

theorem reached (m : Home v t x u) : x+v*((u:Int)-t)=0 := by
  induction m with
  | stop => simp
  | @tick t x u h _ ih =>
    rw [Int.ofNat_succ,show (u:Int)-(↑t+1)=u-t-1 by omega,Int.mul_sub,Int.mul_one] at ih
    omega

end Rule30.Rotor.Front.Pair.Compass.Duo
