import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAtlasFalse

/-! West of a late enough starting point, a whole half-line of cells is just the periodic program, even some distance to the east of that point. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
open RingScan Carry Shadow.Control Counter Growth
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {x : Row} {G i j k : Nat} {p q : Point}

def cost (G d k : Nat) := (8224*G+(scale G-1))*(d*k)
def width (G d k : Nat) := 181116*G*(d*k)

theorem place (G d k : Nat) : point G d k=(15*cost G d k,width G d k) := by
  rw [point,beam,formula,cost,width,Nat.add_mul (8224*G),Nat.mul_add 15]
  simp only [←Nat.mul_assoc]

theorem plus (G d j k : Nat) :
    point G d (j+k)=Flow.Paths.join (point G d j) (point G d k) := by
  rw [point,point,point,add,Nat.mul_add]

theorem west (f : repeatable x M G i) (z : Nat) :
    x (407-↑z)=Flow.film (bank M G) 0 z := by
  obtain ⟨a,n,B,_,rfl⟩ := f
  rw [Flow.row,Double.config,RingScan.row,if_neg (by omega),Flow.ready,Flow.page,Rec.concat,
    if_neg (by omega)]
  apply congrArg (Flow.film (bank M G) 0)
  omega

theorem unspent (f : repeatable x M G i) (u : Nat) (l : u≤M.d*i) (z : Nat) :
    Flow.view x (15*u) 0 (407-↑z)=Flow.film (bank M G) 0 z := by
  obtain ⟨a,n,B,b,rfl⟩ := f
  have e := Flow.delay b (Nat.add_sub_of_le l) (bank M G)
  rw [Flow.row,Flow.later,e,Nat.add_zero,Double.config,RingScan.row,
    if_neg (by omega),Flow.ready,Flow.page,Rec.concat,if_neg (by omega)]
  apply congrArg (Flow.film (bank M G) 0)
  omega

theorem cover (f : repeatable x M G i) (l : cost G M.d k≤M.d*i) (z : Nat) :
    Flow.Relay.move x (point G M.d k) (407+↑(width G M.d k)-↑z)=
      Flow.film (bank M G) 0 z := by
  rw [←unspent f _ l z,Flow.Relay.move,place]
  dsimp only [Flow.view]
  exact congrArg (Rule30.run x (15*cost G M.d k)) (by omega)

theorem stock (h : Room M G) (l : cost G M.d k≤M.d*(i+j)) (z : Nat) :
    Flow.Relay.move (rowAt M G i) (point G M.d (j+k)) (407+↑(width G M.d k)-↑z)=
      Flow.film (bank M G) 0 z := by
  rw [plus,←Flow.Relay.joined]
  exact cover (all h i j).2 l z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Spine.Atlas
