import Rule30.CompassGrowthCounterRaceFeedback
import Rule30.CompassGrowthCounterWaveSeed

/-!
Guard the two launch cells on the lower side using the fixed
continuation at distances n > 0. The inverse update uses only
earlier boundary values, irrespective of the control outcome.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
open Queue.Flare (bit)
open Stop.Wave (back)
open Ruler (frame)

def wall (j : Int) := bit (246+j)
def target (b : Bool) : Row := fun j =>
  if j=16 then true else if j=15 then !b else
  if 6≤j ∧ j≤14 then (42:Nat).testBit (j-6).toNat else wall j

def pad (n : Nat) := target false (15-↑n)
def edge (p y : Nat) := ray p y-1

def guard (p y : Nat) : Nat → Nat → Bool
  | 0 => pad
  | k+1 =>
    let z := frame (source p y) (finish p y-(k+1))
    back (z (edge p y)) (z (edge p y+1)) (guard p y k)

def feed (p y : Nat) : Row := fun j =>
  if j<edge p y then guard p y (finish p y) (edge p y-j).toNat else source p y j


variable (p y : Nat)

theorem boundary {t : Nat} {j : Int} (h : edge p y+↑t≤j) :
    run (feed p y) t j=run (source p y) t j := by
  apply light_cone
  intro i a _
  rw [feed,if_neg (by omega)]


theorem behind {t : Nat} {j : Int} (h : ray p y+↑t<j) :
    run (feed p y) t j=run ether t j := by
  rw [boundary _ _ (by unfold edge;omega),higher _ _ _ h]

/-- The inverse recurrence cancels on every positive distance.
There is no constraint or lookahead at distance zero. -/
theorem forward {t k : Nat} (a : t+k=finish p y) (n : Nat) (b : 0<n) :
    run (feed p y) t (edge p y-↑n+↑t)=guard p y k n := by
  induction t generalizing k n with
  | zero =>
    rw [run,feed,if_pos (by omega),show (edge p y-(edge p y-↑n+↑(0:Nat))).toNat=n by omega,
      show finish p y=k by omega]
  | succ t ih =>
    have h (m : Nat) : run (feed p y) t (edge p y-↑m+↑t)=guard p y (k+1) m := by
      by_cases hm : 0<m
      · exact ih (by omega) _ hm
      rw [show m=0 by omega]
      simp only [Int.natCast_zero,Int.sub_zero,boundary p y (Int.le_refl _),guard,back,
        show finish p y-(k+1)=t by omega,frame]
    rw [run,step,show edge p y-↑n+↑(t+1:Nat)-1=edge p y-↑n+↑t by omega,
      show edge p y-↑n+↑(t+1:Nat)=edge p y-↑(n-1:Nat)+↑t by omega,h,h]
    match n with
    | 1 =>
      rw [show edge p y-↑(1-1:Nat)+↑t+1=edge p y+1+↑t by omega,boundary p y (by omega)]
      simp [guard,back,frame,show finish p y-(k+1)=t by omega,localRule]
    | m+2 =>
      rw [show edge p y-↑(m+2-1:Nat)+↑t+1=edge p y-↑m+↑t by omega,h]
      simp [guard,back,localRule]


theorem complete : run (feed p y) (finish p y)=target (send (phase y)) := by
  funext j
  by_cases a : 16<j
  · rw [behind _ _ (by unfold finish ray;omega),periodic,target,if_neg (by omega),
      if_neg (by omega),if_neg (by omega),wall]
    apply Queue.Flare.same
    unfold finish visit base
    omega
  by_cases b : j=16
  · have f := outer p y (finish p y)
    rw [show ray p y+↑(finish p y)=16 by unfold ray finish;omega,
      Queue.Flare.same (j:=262) (by unfold index ray finish visit base;omega)] at f
    rw [b,boundary p y (by unfold edge ray finish;omega),f,target,if_pos rfl]
    decide +kernel
  by_cases c : j=15
  · rw [c,boundary p y (by unfold edge ray finish;omega),output,target,if_neg (by decide),if_pos rfl]
  have f := forward p y (t:=finish p y) (k:=0) (by omega) (15-j).toNat (by omega)
  rw [show edge p y-↑(15-j).toNat+↑(finish p y)=j by unfold edge ray finish;omega,guard,pad,
    show (15:Int)-↑(15-j).toNat=j by omega] at f
  rw [f,target,target,if_neg b,if_neg b,if_neg c,if_neg c]

theorem low (b : Bool) {j : Int} (h : j<6) : target b j=wall j := by
  rw [target,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem wall_base (b : Bool) : Queue.Flare.Base (target b) 6 (color 6) := by
  intro j l
  rw [low _ l,wall]
  apply Queue.Flare.same
  unfold color
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
