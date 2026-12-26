import Rule30.SuccinctBalanceRecord

/-! Follow the still-quiet plate to every entry. A cell in this
plate has the same past on the live and disabled orbits up to the
boundary instant. The latter orbit repeats every 29 ticks on the
entire western suffix. -/
namespace Rule30.LampStop.Carrier29.Rim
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
set_option maxRecDepth 3500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
attribute [local irreducible] Rule30.run
set_option maxHeartbeats 4900000
variable {x y : Row} {s z : RingScan.Tape} {v : Plan} {n i j t k d u r : Nat} {b : Bool}

def Waiting (x y : Row) (d t : Nat) :=
  Tile.Trail x y d t ∧ Quiet (frame y t) d 0

theorem preceded (a : Tile.Trail x y d t) (g : Waiting (frame x t) (frame y t) d u) :
    Waiting x y d (t+u) := by
  refine ⟨hold a g.1,?_⟩
  rw [Ruler.add]
  exact g.2

theorem along (h : Machine x n 0 (feed v i)) (a : Rest y n (feed v i)) (j : Nat) :
    Waiting x y (n+29332*j+16096) (21618*j+11756) := by
  induction j generalizing x y n i with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero]
    exact ⟨settle h a,a.align h.space⟩
  | succ j ih =>
    have p := again h 1
    rw [Nat.mul_one,Nat.mul_one] at p
    have q := ih p (a.record h.space 2)
    rw [show n+29332*(j+1)+16096=n+29332+29332*j+16096 by omega,
      show 21618*(j+1)+11756=21618+(21618*j+11756) by omega]
    apply preceded _ q
    intro r l
    exact together h a (by omega)

theorem reserve (h : Machine x n (266*k) (feed v i)) (a : Rest y n (feed v i)) (j : Nat) :
    Waiting x y (n+29332*(k+j)+16096) (29332*k+(21618*j+11756)) := by
  induction k generalizing x y n i with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add]
    exact along h a j
  | succ k ih =>
    have q := ih (debit h) (a.record h.space 268)
    rw [show n+29332*(k+1+j)+16096=n+29332+29332*(k+j)+16096 by omega,
        show 29332*(k+1)+(21618*j+11756)=29332+(29332*k+(21618*j+11756)) by omega]
    apply preceded _ q
    intro r e
    exact together h a (by omega)

def location (w : List Bool) (j : Nat) := 16098+29332*(count w+j)
def visit (w : List Bool) (j : Nat) := 11762+29332*count w+21618*j

theorem priorPlate (v : Plan) (w : List Bool) (j : Nat) :
    Waiting (row v w true) (row v w false) (location w j) (visit w j) := by
  have e := off v w
  have a : Rest (frame (row v w false) 6) 2 (feed v 0) := by
    have y := Rearm.release (s:=feed v 0) (n:=2) (by decide)
      (Before.seen (p:=23) (t:=6) (fun i _ => e i)) (boundary v w false)
    rw [show (Rearm.carrier 23 6).length=6 by simp [Rearm.carrier]] at y
    exact ⟨y,later e (by decide)⟩
  have g := reserve (launch v w) a j
  rw [show location w j=2+29332*(count w+j)+16096 by unfold location;omega,
    show visit w j=6+(29332*count w+(21618*j+11756)) by unfold visit;omega]
  apply preceded _ g
  have f : Before (row v w true) 2 23 6 := fun i l => (arrival v w).prior i (by omega)
  exact (Tile.startTogether ((boundary v w true).trans (boundary v w false).symm)
    (by decide) f e).west (by omega)

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
