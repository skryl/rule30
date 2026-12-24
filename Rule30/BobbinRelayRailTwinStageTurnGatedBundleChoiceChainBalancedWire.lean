import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedLane

/-!
Six fixed lanes suffice for any compiled counter program. A local
hop from each cell puts its lane onto the payment chase.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 2300
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Flow.Paths (Point localStep tap)

variable {M : Machine} {G d a k i : Nat} {l : Option Nat} {x : Row}

def channels (m : Nat) :=
  none :: ([2,3,6,12,18] : List Nat).map (fun n => some ((m+1)*n))

def link (G d : Nat) (l : Option Nat) : Point :=
  ((origin G d).1-(wire G l).1,(origin G d).2-(wire G l).2)

theorem joined (p : 0<d) (v : d≤G) (w : bounded G l) :
    localStep (wire G l) ∧ localStep (link G d l) ∧
      Flow.Paths.join (wire G l) (link G d l)=origin G d := by
  cases l <;>
    dsimp only [wire,link,localStep,origin,offset,delay,bounded,Option.getD,
      Tag.Return.Needle.entry,Tag.Return.Needle.stamp,Tag.Return.Needle.slab,
      Flow.Paths.join] at w ⊢ <;>
    refine ⟨by omega,by omega,?_⟩ <;> apply Prod.ext <;> dsimp <;> omega

theorem armed (p : 0<d) (v : d≤G) (w : bounded G l) (k : Nat) :
    Flow.Paths.join (port G k l) (link G d l)=chase G d (l.getD d) k 0 := by
  rw [port,associating,(joined p v w).2.2,chase,(start ..).2]

theorem channelsSize (m : Nat) : (channels m).length=6 := by simp [channels]

theorem covers {m : Nat} (u : Two.Ray.Table m) (i : Nat) :
    linePort (Two.Residue.compile u) i ∈ channels m := by
  let M := Two.Residue.compile u
  rw [linePort]
  cases e : M.lookup i with
  | none => exact List.Mem.head _
  | some z =>
    obtain ⟨r,s,y⟩ := (Two.Residue.shape u ⟨_,Nat.mod_lt i M.pos⟩ z e).2
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,s,congrArg some y.symm⟩)

theorem allBounded {m : Nat} (u : Two.Ray.Table m) (v : l∈channels m) :
    bounded (Charged.scale (Two.Residue.compile u).d) l := by
  change bounded (Charged.scale ((m+1)*6)) l
  unfold bounded Charged.scale
  simp [channels] at v
  rcases v with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega

theorem singleLow {m : Nat} (u : Two.Ray.Table m)
    (f : Active x (Two.Residue.compile u) (Charged.scale (Two.Residue.compile u).d) i) :
    let G := Charged.scale (Two.Residue.compile u).d
    ∃l∈channels m, triggered x G i l ∧ ∀b∈channels m, triggered x G i b → b=l :=
  ⟨_,covers u i,emits (spacious u) f,fun _ w => (selected (spacious u) f (allBounded u w)).mp⟩

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
