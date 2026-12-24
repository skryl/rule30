import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedMove

/-!
An unscaled integer drives the index trigger. The only bounded datum
obtained by the probe is the physical opcode. There is no register for
the index modulo the table dimension.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Flow.Paths (Point tap localStep)
open Tag.Return.Needle (stamp entry slab)

variable {G i k j : Nat} {M : Machine} {x : Row}

def beat (G k z : Nat) := stamp G (4*k) z
def pace (G : Nat) := scale G+1

def gate (G k : Nat) := beat G k (pace G*k)
def code (G k j : Nat) := entry G (4*k) (pace G*k+j)

theorem localBeat (G k z : Nat) : localStep (beat G k z) :=
  Tag.Return.Needle.localStamp ..

theorem sum (G k z m v : Nat) :
    Flow.Paths.join (beat G k z) (beat G m v)=beat G (k+m) (z+v) := by
  rw [beat,beat,beat,Tag.Return.Needle.sum,Nat.mul_add]

theorem same (g : 0<G) {u v : Nat} :
    beat G i u=beat G k v ↔ i=k ∧ u=v := by
  rw [beat,beat,Tag.Return.Needle.same g]
  omega

theorem span (h : Room M G) (k : Nat) :
    Flow.elapsed (bank M G) (base G k)=30840*(G*(4*k)) ∧
    Flow.distance (bank M G) (base G k)=45279*(G*(4*k)) := by
  have e := (complete h k).2.2
  rw [(Tag.Return.motion ..).1,(Tag.Return.motion ..).2,e,base,Nat.add_mul]
  omega

theorem center (h : Room M G) (k : Nat) :
    Flow.elapsed (bank M G) (base G k+G)=30840*(G*(4*k))+15990*G ∧
    Flow.distance (bank M G) (base G k+G)=45279*(G*(4*k))+23483*G := by
  have u := (halfDirect (h.2 k).1 (complete h k) (opSlot h k)).2
  rw [(Tag.Return.motion ..).1,(Tag.Return.motion ..).2,u,base,Nat.add_mul]
  omega

theorem index (h : Room M G) (f : Active x M G i) (l : k≤i) :
    tap x (gate G k)=(k != i) := by
  obtain ⟨y,n,B,p,rfl⟩ := f
  have t := (Flow.screen p (bank M G) (base G k)).1
  rw [(complete h k).2.1] at t
  have w := t (pace G*k) (by rw [pace,Nat.add_mul (scale G) 1,Nat.one_mul];omega)
  rw [Flow.front,(span h k).1,(span h k).2] at w
  refine Eq.trans w ?_
  apply Bool.eq_iff_iff.mpr
  rw [pace,Nat.add_mul (scale G) 1,Nat.one_mul]
  simp only [bne_iff_ne];omega

theorem instruction (h : Room M G) (f : Active x M G i) (l : j≤Charged.opcode M i+1) :
    tap x (code G i j)=(j != Charged.opcode M i+1) := by
  obtain ⟨y,n,B,p,rfl⟩ := f
  have t := (Flow.screen p (bank M G) (base G i+G)).1
  rw [(halfDirect (h.2 i).1 (complete h i) (opSlot h i)).1] at t
  have w := t (pace G*i+j) (by rw [pace,Nat.add_mul (scale G) 1,Nat.one_mul];omega)
  rw [Flow.front,(center h i).1,(center h i).2] at w
  refine Eq.trans ?_ (Eq.trans w ?_)
  · dsimp only [tap,code,entry,Flow.Paths.join,slab,stamp]
    congr 1 <;> omega
  apply Bool.eq_iff_iff.mpr
  rw [pace,Nat.add_mul (scale G) 1,Nat.one_mul];simp only [bne_iff_ne];omega

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
