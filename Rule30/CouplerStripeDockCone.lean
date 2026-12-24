import Rule30.CouplerStripeDockWindow

/-! The preparation condition is wholly local. Truncating
a tail outside the necessary cone gives the same countdown for any
actual tail, including the silent periodic carrier. -/
namespace Rule30.WriteChain.Dock
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def limit (m : Nat) : Int := ↑(pin m)+↑(clock (steps m)+16:Nat)

def cap (x : Row) (m : Nat) : Row := fun i =>
  if i≤limit m then x i else decide (i=limit m+1)

theorem covered (x : Row) (m : Nat) : Near x (cap x m) (limit m) := by
  intro i l
  rw [cap,if_pos l]

theorem capped (x : Row) (m : Nat) :
    Splice.Ended (cap x m) (↑(pin m)+1+↑(clock (steps m)+16:Nat)) := by
  rw [show (↑(pin m):Int)+1+↑(clock (steps m)+16:Nat)=limit m+1 by unfold limit;omega]
  constructor
  · rw [cap,if_neg (by omega),decide_eq_true rfl]
  intro i l
  rw [cap,if_neg (by omega),decide_eq_false (Int.ne_of_gt l)]

theorem Prepared.free {x : Row} {m : Nat} (h : Prepared x m) :
    Countdown x m (x (pin m)) := by
  have g := covered x m
  have p : Prepared (cap x m) m :=
    fun i l u => (g i (by unfold limit;omega)).symm.trans (h i l u)
  have y := p.run (capped _ _)
  rw [←g _ (by unfold limit;omega)] at y
  refine ⟨rfl,?_,?_⟩
  · intro j l
    dsimp only
    have a := g.after (clock j)
    rw [a _ (by unfold limit clock;rw [Splice.position];unfold steps at *;omega),
      a _ (by unfold limit clock;omega)]
    exact y.tests _ l
  intro j l d u
  have a := g.after (clock j+d)
  rw [aligned,a _ (by unfold limit clock;rw [Splice.position];unfold steps at *;omega),
    a _ (by unfold limit clock;rw [Splice.position];unfold steps at *;omega)]
  exact y.motion _ l _ u

end Rule30.WriteChain.Dock
