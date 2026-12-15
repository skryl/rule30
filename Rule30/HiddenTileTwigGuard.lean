import Rule30.HiddenTileTwigHistory

/-! Recover the prescribed data just below the nine exposed guard
sites. The continuation is independent of both slots and of edits. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot)
open Pine (Below)
open Fir (view)
open Restart (under)
open Ruler (frame)
open Two.Feedback.Control.Dense (load)
open Mast (row)

def clock (t : Nat) :=
  if t<7375 then Birch.pair (Pine.field t (7375-t)) (Pine.field t (7374-t)) else 0
def target (y : Row) := view (load commands y) (-9)
def source (i : Slot) (y : Row) : Row := fun j =>
  if j< -7376 then under clock 0 7376 (target y) j else row (seed i) j
def Ready (x : Row) (i : Slot) (y : Row) := ∀j,j<7410 → x j=source i y j

structure Follow (v : Nat → Row) (w : Nat → Row) (y : Row) : Prop where
  lower : ∀ j,j< -7376 → v 0 j=under clock 0 7376 (target y) j
  agree : ∀ (t : Nat) (j : Int),-7376+↑t≤j → j+↑t<7410 → v t j=w t j
  step : ∀ t,t<7376 → ∀j,j<0 → v (t+1) j=Rule30.step (v t) j

variable {v w : Nat → Row} {i : Slot} {x y : Row} {d j t : Nat}

theorem Follow.pairs (f : Follow v w y) (g : Result w i) (l : t<7376) :
    Strip (v t) (-7376+↑t) 2 (clock t) := by
  intro m a
  rw [f.agree _ _ (by omega) (by omega)]
  rw [clock]
  split
  · rcases show m=0 ∨ m=1 by omega with rfl|rfl
    · rw [show (-7376:Int)+↑t+↑(0:Nat)= -1-↑(7375-t:Nat) by omega,
        g.common _ (by omega)]
      exact (show ∀a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
    rw [show (-7376:Int)+↑t+↑(1:Nat)= -1-↑(7374-t:Nat) by omega,
      g.common _ (by omega)]
    exact (show ∀a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _
  rw [show t=7375 by omega]
  rcases show m=0 ∨ m=1 by omega with rfl|rfl
  · exact (g.common 7375 (by decide)).pin.trans (by decide)
  exact g.edge

theorem Follow.enter (f : Follow v w y) (g : Result w i) :
    Below (v 7376) 0 (target y) := by
  let out := fun r : Nat => target y (0-↑r-1)
  have h (t u : Nat) (l : t+u=7376) : ∀ j : Nat,
      v t (-7376+↑t-↑j-1)=Restart.rewind clock t u out j := by
    induction t generalizing u with
    | zero =>
      intro j
      rw [f.lower _ (by omega),under,show u=7376 by omega,
        show ((0:Int)-↑(7376:Nat)-(-7376+↑(0:Nat)-↑j-1)-1).toNat=j by omega]
    | succ t ih =>
      intro j
      have q : Strip (frame (v t) 0) (-7376+↑t) 2 (clock t) := by
        rw [Ruler.origin];exact f.pairs g (by omega)
      have z := Restart.recover (y:=Restart.rewind clock (t+1) u out) q
        (fun k => by rw [Ruler.origin];exact ih (u+1) (by omega) k) j
      rw [f.step _ (by omega) _ (by omega),
        show (-7376:Int)+↑(t+1)-↑j-1= -7376+↑t-↑j-1+↑(0+1:Nat) by omega]
      exact z
  intro j l
  have u := h 7376 0 rfl (-1-j).toNat
  rw [Restart.rewind] at u
  dsimp only [out] at u
  rwa [show (-7376:Int)+↑(7376:Nat)-↑(-1-j).toNat-1=j by omega,
    show (0:Int)-↑(-1-j).toNat-1=j by omega] at u

end Rule30.HiddenTile.Twig
