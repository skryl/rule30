import Rule30.BobbinRelayRailTwinStageRaceOpposedBridgeRead

/-!
The advancing whole-front copies and conditional rear countdown
use exactly the same bounded operands, setup row and periodic tail.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Square

def x (N i j : Nat) := Keep.Grid.tape N i j tail
def row0 (N i j : Nat) := Keep.Grid.config N i j tail
def width (N i j : Nat) := Keep.Grid.west N i j
def size (N : Nat) := Keep.Grid.horizon N+708
def tick (N r : Nat) := 122+Drain.stamp (size N) r
def site (N r : Nat) : Int := ↑(tick N r)-707-268*↑r

variable {N i j r : Nat}

theorem west (N i j r : Nat) :
    row0 N i j (-↑r)=Keep.stock tail r := Keep.Grid.fixed _ _ _ _ _

theorem periodicWest (N i j r : Nat) :
    row0 N i j (-↑(708+268+r))=row0 N i j (-↑(708+r)) :=
  (west _ _ _ _).trans ((congrFun periodic r).trans (west _ _ _ _).symm)

theorem joint (u : i≤N) (v : j≤N) :
    Joint (steps (x N i j) 2) (width N i j)
      (Keep.Grid.front N i) (Keep.Grid.back j) false := Keep.Grid.square u v _

theorem recurring (u : i≤N) (v : j≤N) (r : Nat) :
    Rule30.run (row0 N i j) (482+180*r) (-225-88*↑r)=(j != 0) := by
  have h := echo (Keep.Grid.positive N i j) (by unfold Keep.Grid.front;omega) (joint u v)
    (Keep.Grid.split N i j tail) r
  have eq : (Keep.Grid.back j != 0)=(j != 0) := by
    cases j with
    | zero => rfl
    | succ j =>
      rw [bne_iff_ne.mpr (show Keep.Grid.back (j+1)≠0 by unfold Keep.Grid.back;omega)]
      rfl
  exact h.trans eq

theorem countdown (u : i≤N) (v : j≤N) (l : r≤154*j+13) :
    Rule30.run (row0 N i j) (tick N r) (site N r)=((r==154*j+13) && !(j==0)) := by
  have bound : width N i j+708≤size N := by
    have h := Drain.Loop.enough u v
    unfold size width Keep.Grid.west Opposed.cut
    omega
  have h := read (Keep.Grid.positive N i j) (by unfold Keep.Grid.front;omega)
    (joint u v) (Keep.Grid.split N i j tail) l bound
  have e : (Keep.Grid.back j==0)=(j==0) := by cases j <;> simp [Keep.Grid.back] <;> omega
  rw [e] at h
  exact h

theorem ordered (N r : Nat) : tick N r+1<tick N (r+1) := by
  have e := Drain.ordered (d:=size N) (by unfold size;omega) r
  unfold tick
  omega

end Square
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
