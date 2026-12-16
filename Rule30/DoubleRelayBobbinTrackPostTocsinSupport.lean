import Rule30.DoubleRelayBobbinTrackPostTocsinCircuit

/-! A return from the same physical site consumes exactly
the number of western cells equal to its duration. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800

def Uses (n : Nat) (f : Row → Row) :=
  ∀{x y : Row} {j : Int}, j<0 →
    (∀t : Int,j+↑n≤t → t<0 → x t=y t) → f x j=f y j

variable {m n : Nat} {f g : Row → Row}

theorem compose (a : Uses m f) (b : Uses n g) :
    Uses (m+n) (fun y => f (g y)) := by
  intro x y j l h
  exact a l fun _ r s => b s fun _ p q => h _ (by omega) q

theorem plain (k : Nat) : Uses (Apex.period k) (issue k) := by
  intro x y j l h
  exact issue_same k l h

theorem finalTurn (k : Nat) : Uses (Apex.period k+1458) (back k) := by
  intro x y j l h
  apply route_same reader (Apex.distance k+162) l
  intro t a b
  apply home.cut b
  intro v c d
  apply carry_same k d
  intro r u z
  have e : reader.width=1661 := rfl
  exact h r (by unfold Apex.distance at a;unfold Apex.period;omega) z

theorem sizeArm (a : Bool) : Uses 70376 (arm a) := by
  cases a
  · exact compose (plain 6) (compose (plain 1) (compose (plain 3) (finalTurn 15)))
  exact compose (plain 6) (compose (plain 2) (compose (plain 3) (finalTurn 14)))

theorem sizeWait (k : Nat) : Uses (17982*k) (wait k) := by
  induction k with
  | zero =>
    intro x y j l h
    exact h j (by omega) l
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact compose (plain 15) ih

theorem sizeGate : Uses 642 Gate.target := by
  intro x y j l h
  apply Direct.agrees (n:=(-j-642).toNat) _ 482 642 Gate.patch Gate.edges _ (by omega) l
  intro r a b
  exact h _ (by omega) b

theorem sizeCore : Uses 51108 core :=
  compose (plain 4) (compose (plain 4) (plain 4))

theorem sizePost : Uses 180472 post := by
  have z : Uses 64361 (Courier.load 0) := by
    intro x y j l h
    exact cut 0 l h
  intro x y j l h
  exact compose z (compose z (compose sizeGate sizeCore)) (x:=x) (y:=y) l h

theorem support (d : Order) : Uses (duration d) (lay d) := by
  rw [show duration d=180472+(17982*d.waits+70376) by unfold duration;omega]
  exact compose sizePost (compose (sizeWait d.waits) (sizeArm d.invert))

end Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
