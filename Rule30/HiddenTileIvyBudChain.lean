import Rule30.HiddenTileIvyBudStore

/-! Every protected intermediate checkpoint admits an immediate
change to just the hidden cell. Both branches complete the same
number of commands and recover the same full western tape. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Two.Feedback Two.Feedback.Control
open Recurrent (frame frame_add)
open Willow (Slot encode)
open Routing.Op (LeftEq)

def stages : Nat → Row → Row
  | 0,y => Dense.load wake y
  | n+1,y => Dense.load spin (stages n y)

def tally (n : Nat) := 3*(n+2)
def recovered (b : Bool) := Willow.pair b b

variable {x y z : Row} {b : Bool} {n u : Nat} {j : Int}

theorem stages.same (k : Nat) (l : j<0)
    (q : ∀a,j+57*↑(k+1:Nat)≤a → a<0 → x a=y a) :
    stages k x j=stages k y j := by
  induction k generalizing j with
  | zero =>
    rw [stages,stages]
    apply Twig.denseSame _ wake.safe l
    intro a e r
    exact q _ (by change j+19*↑(3:Nat)≤a at e;omega) r
  | succ k ih =>
    rw [stages,stages]
    apply Twig.denseSame _ spin.safe l
    intro a e r
    apply ih r
    intro m t p
    exact q _ (by change j+19*↑(3:Nat)≤a at e;omega) p

theorem Dormant.finish (g : Dormant x (stages n y) b) :
    Five.Held (frame x (3*(n+1))) y (encode (recovered b)) := by
  induction n generalizing x with
  | zero => exact g.read
  | succ n ih =>
    rw [show 3*(n+1+1)=3+3*(n+1) by omega,frame_add]
    exact ih g.keep

theorem Dormant.advance (g : Dormant x (stages (u+n) y) b) :
    Dormant (frame x (3*u)) (stages n y) b := by
  induction u generalizing x with
  | zero =>
    rw [Nat.zero_add] at g
    rw [Nat.mul_zero,Recurrent.frame_zero]
    exact g
  | succ u ih =>
    rw [show u+1+n=u+n+1 by omega] at g
    rw [show 3*(u+1)=3+3*u by omega,frame_add]
    exact ih g.keep

theorem Residue.stored (g : Residue x (stages (n+1) y) b) (l : u≤n) :
    Dormant (frame x (3*(u+1))) (stages (n-u) y) b := by
  have h := g.capture
  rw [show n=u+(n-u) by omega] at h
  rw [show 3*(u+1)=3+3*u by omega,frame_add]
  exact h.advance

theorem Residue.finish (g : Residue x (stages (n+1) y) b) :
    Five.Held (frame x (tally n)) y (encode (recovered b)) := by
  rw [show tally n=3+3*(n+1) by unfold tally;omega,frame_add]
  exact g.capture.finish

theorem Residue.change (g : Residue x (stages (n+1) y) b) (l : u≤n) :
    Five.Held (frame (Mast.flip (frame x (3*(u+1))) 10) (3*(n-u+1)))
      y (encode (recovered (!b))) :=
  (g.stored l).swap.finish

end Rule30.HiddenTile.Ivy.Bud
