import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTrail

/-!
Only the data probe receives command fields. Its three local choices are finite types.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {x : Row} {p : Point} {G d k a z w : Nat}

/-- Each probe has only its own trail, one turn and one ray. -/
def Clock (x : Row) (G d : Nat) (p : Point) :=
  ∃e,Turn x (clockStep G d) e ∧ Ray e (Spine.beam G 1) p

def Data (x : Row) (G d : Nat) (p : Point) :=
  ∃e,Turn x (dataStep G d) e ∧
    ∃a : Fin G,∃z : Fin (G+1),∃w : Fin G,
      let c := Spine.offset d z w
      Tandem.read (Flow.Relay.move x e) G a z w ∧ 0<c ∧
      Ray (Flow.Paths.join e (Spine.beam G c)) (beat G (span d a) (speed G d a)) p

def Halt (x : Row) (G d : Nat) :=
  ∃e,Turn x (dataStep G d) e ∧ tap (Flow.Relay.move x e) (Balanced.wire G none)=false

theorem branch :
    Spine.scans x G d k a z w ↔ Junction.trigger x G d k ∧
      Tandem.read (Flow.Relay.move x (Junction.mark G (Junction.pace G d) k)) G a z w := by
  simp only [Spine.scans,Tandem.read,Junction.fields,Junction.armed,Junction.rate,
    Junction.command,Junction.select,Junction.fee,Balanced.absolute,
    Bool.false_eq_true,if_false,false_or]
  constructor
  · rintro ⟨u,v,r,s,b,c,⟨⟨h,e⟩,j,m⟩,y⟩
    exact ⟨h,u,v,r,s,b,c,⟨e,j,m⟩,y⟩
  rintro ⟨h,u,v,r,s,b,c,⟨e,j,m⟩,y⟩
  exact ⟨u,v,r,s,b,c,⟨⟨h,e⟩,j,m⟩,y⟩

theorem clockPath : Clock x G d p ↔ ∃j m,launch x G d j ∧ guide G d j m=p := by
  constructor
  · rintro ⟨e,u,b⟩
    obtain ⟨j,r,t⟩ := clockTurn.mp u
    subst e
    obtain ⟨m,w⟩ := (along (guide G d j) (motion G d j 0).2.2.1
      (fun k => (motion G d j k).2.2.2)).mp b
    exact ⟨j,m,r,w⟩
  rintro ⟨j,m,r,w⟩
  exact ⟨_,clockTurn.mpr ⟨j,r,rfl⟩,(along (guide G d j) (motion G d j 0).2.2.1
    (fun k => (motion G d j k).2.2.2)).mpr ⟨m,w⟩⟩

theorem haltPath : Halt x G d ↔ stop x G d := by
  simp only [Halt,stop,dataTurn,Junction.alarm,Junction.armed,Junction.rate,Junction.command,
    Balanced.absolute,Bool.false_eq_true,false_or,if_false]
  constructor
  · rintro ⟨e,⟨k,h,u⟩,v⟩
    subst e
    exact ⟨k,h,v⟩
  rintro ⟨k,h,v⟩
  exact ⟨_,⟨k,h,rfl⟩,v⟩

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
