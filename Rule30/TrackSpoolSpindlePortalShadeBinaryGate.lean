import Rule30.TrackSpoolSpindlePortalShadeBinaryCarry

/-!
Observe the two actual inputs and the affected cell of the quotient
operation. One input is the arriving command. The other is the
rank digit itself on odd ranks by distance. Recovering the update
from these inputs needs one more ordinary Rule 30 tick.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Binary
open Front
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Crystal
variable {x : Tape} {n d j t i k m : Nat} {u v : Trace}
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
variable {v₀ : List Op} {a : Bool} {r : Nat}

def instant (v : List Op) (a : Bool) (r t : Nat) :=
  Rule30.run (board v a r) (start v+t)
def sign (v : List Op) (k m : Nat) := site v (point k m) (index k)
def advance (x : Row) (z : Int) := Rule30.step x (z-1) ^^ x (z-2)

theorem advancing (x : Row) (z : Int) : advance x z=(x (z-1) || x z) := by
  rw [advance,Rule30.step,localRule,show z-1-1=z-2 by omega,show z-1+1=z by omega]
  exact (by decide : ∀a b : Bool,(a ^^ b ^^ a)=b) _ _

theorem neighbors (h : Restart.Valid v₀ (0,a)) (u : 0<k) (l : k≤r)
    (b : 2^k*m≤Board.count v₀ a) :
    let i := Board.count v₀ a
    let y := instant v₀ a r (point k m)
    let z := sign v₀ k m
    y z=terminal k i m ∧ y (z-1)=sideBit k (odd m) ∧
    Rule30.step y (z-1)=(y (z-2) ^^ command k i m (odd m)) := by
  obtain ⟨p,w⟩ := setup h r
  have g := room l
  obtain ⟨_,t,e,_⟩ := segment (u:=mark _) (i:=Board.count v₀ a) p
    (fun j e=>w j (by omega)) b
  have v : 2≤port v₀ := by unfold port;omega
  have d := neighbor u v (stage u b t) e
  rw [←steps_add,Nat.add_assoc] at d
  have f := (launches h l b).2.1
  rw [project] at f
  rw [f] at d
  have q : instant v₀ a r (point k m) (sign v₀ k m-1)=sideBit k (odd m) := by
    rw [sign,show site v₀ (point k m) (index k)-1=site v₀ (point k m) (index k+1)
      by unfold site;omega]
    exact (project ..).trans d
  have t : instant v₀ a r (point k m) (sign v₀ k m)=terminal k (Board.count v₀ a) m :=
    sees h u l b
  dsimp only
  refine ⟨t,q,?_⟩
  rw [Rule30.step,localRule,show sign v₀ k m-1-1=sign v₀ k m-2 by omega,
    show sign v₀ k m-1+1=sign v₀ k m by omega,t,q,command]

theorem acted (h : Restart.Valid v₀ (0,a)) (u : 0<k) (l : k≤r)
    (b : 2^k*m≤Board.count v₀ a) :
    read v₀ a r (point k m+1) (hit k)=
      (read v₀ a r (point k m) (hit k) ^^ command k (Board.count v₀ a) m (odd m)) := by
  have f := (neighbors h u l b).2.2
  rw [read,read,←Nat.add_assoc,Rule30.run,
    show site v₀ (point k m+1) (hit k)=sign v₀ k m-1 by unfold sign site hit;omega,
    show site v₀ (point k m) (hit k)=sign v₀ k m-2 by unfold sign site hit;omega]
  exact f

end Binary
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
