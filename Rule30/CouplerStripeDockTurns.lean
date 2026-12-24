import Rule30.CouplerStripeDockCone

/-! Before contact every return counts down with the unmodified
bit. At contact the same mechanism takes the value just written. -/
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

def head (m : Nat) := 5+steps m

def pulse (x : Row) (m N j d : Nat) :=
  let t := turn N j+clock (steps m)+d
  let z : Int := 2*↑(head m)+1+↑(shift N j)
  run x t z=false ∧ run x t (z+1)=true

def reply (r s : Bits) (q j : Nat) : Bool := if j=q then result r s else old r

structure Turns (x : Row) (m N q : Nat) (r s : Bits) : Prop where
  count : ∀j≤q,Countdown (current x (shift N j)) m (reply r s q j)
  timing : ∀j≤q,∀d≤8,pulse x m N j d ↔ pause (reply r s q j)≤d

variable {x : Row} {r s : Bits} {m N q n : Nat}

theorem order (p : Period r m N) {j : Nat} (l : j<q) : turn N j<turn N q := by
  unfold turn shift
  have g := Nat.mul_lt_mul_of_pos_left l (Nat.mul_pos (by decide : 0<6) p.1)
  omega

theorem preceding (h : Ready x r m (turn N q)) (p : Period r m N)
    {j : Nat} (l : j<q) : current x (shift N j) (pin m)=old r := by
  have c := port x (shift N j) m 0
  rw [Int.add_zero,Int.add_zero] at c
  have a := h.drives _ (order p l)
  have even : turn N j%2=0 := by
    rw [turn,shift,Nat.mul_assoc]
    omega
  rw [drive,if_neg (by unfold turn;omega),if_pos even] at a
  exact c.trans (Prod.mk.inj a).1


theorem physical {j : Nat} {b : Bool}
    (h : Countdown (current x (shift N j)) m b) (d : Nat) (l : d≤8) :
    pulse x m N j d ↔ pause b≤d := by
  have g := h.motion _ (Nat.le_refl _) d l
  rw [if_pos rfl,aligned,actual,actual,←Nat.add_assoc] at g
  unfold pulse head turn
  dsimp only
  rw [show (2:Int)*↑(5+steps m:Nat)+1+↑(shift N j)+1=2*↑(5+steps m:Nat)+2+↑(shift N j) by omega]
  exact g

theorem turns (h : Ready x r m (turn N q)) (p : Period r m N)
    (f : current x (shift N q) (pin m)=result r s) :
    Turns x m N q r s := by
  have g (j : Nat) (l : j≤q) : Countdown (current x (shift N j)) m (reply r s q j) := by
    have a : turn N j≤turn N q := by
      unfold turn shift
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _
    have b : Prepared (current x (shift N j)) m := h.returns p j a
    have v : current x (shift N j) (pin m)=reply r s q j := by
      rw [reply]
      split
      next a => rw [a,f]
      next a => exact preceding h p (by omega)
    rw [←v]
    exact b.free
  exact ⟨g,fun j l => physical (g j l)⟩

end Rule30.WriteChain.Dock
