import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismLocal

/-!
The finite phase update preserves both absolute positions.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Prism
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Beacon (Valid)
open Two.Ray (Table)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

variable {d r t i j c : Nat} {u : Mode} {m : Move} {s : State} {p : Point}

def residue (r t : Nat) : Fin 24686 :=
  ⟨(2*t+24685-24685*r)%24686,Nat.mod_lt _ (by decide)⟩

/-- Coordinates used in the proof, with the primary offset chosen
for its current mode. The decision table has no access to these. -/
def picture (u : Mode) (r t : Nat) : State :=
  ⟨⟨u,residue r t⟩,
   ⟨15*t+u.offset.1,543348*r+u.offset.2,543348*image r t⟩⟩

def Here (c : Nat) (u : Mode) (p : Point) (s : State) :=
  ∃r t,p=Flow.Paths.join (pivot c) (Tandem.point 3 r t) ∧
    24685*r≤2*t ∧ s=picture u r t

theorem carry (g : 24685*r≤2*t) (a : 24685*i≤2*j) :
    let v := (residue r t).val+(2*j-24685*i)
    image (r+i) (t+j)=image r t+v/24686 ∧
      (residue (r+i) (t+j)).val=v%24686 := by
  dsimp only [image,residue]
  omega

theorem transported (g : 24685*r≤2*t) (b : Safe d u m) :
    let w := picture u r t
    picture m.out (r+m.r) (t+m.t)=
      ⟨update w.ctrl m,w.atPoint.add (displacement w.ctrl m)⟩ := by
  have a := offsets u
  have z : 0<m.r := by unfold Safe at b; omega
  have t₁ := b.1
  obtain ⟨e,l⟩ := carry (i:=m.r) (j:=m.t) g (by omega)
  have p : residue (r+m.r) (t+m.t)=⟨advance (picture u r t).ctrl m%24686,Nat.mod_lt _ (by decide)⟩ :=
    Fin.ext l
  dsimp only [picture,Cursor.add,update,displacement]
  rw [p,e,Nat.mul_add 543348 (image r t)]
  dsimp only [advance,picture]
  congr 2 <;> omega

theorem initial (c : Nat) : Here c (.gate 0) (pivot c) startState := by
  refine ⟨0,0,?_,by decide,?_⟩
  · simp [Tandem.point,Flow.Paths.join]
  rfl

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
