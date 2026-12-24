import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJunctionCells

/-!
A single high pulse at the PLUS gate tests the residue correction
on every candidate without counting successes or observing any earlier cell.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 1400
set_option maxHeartbeats 1800000

namespace Chain

namespace Junction
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded channels weight payment)
open Flow.Paths (Point tap localStep)

open Tag.Return (fuel)
variable {M : Machine} {x : Row} {G A i y j z : Nat} {u : Flow.Program}

def reach (G z : Nat) : Point := (31995*G+14850*z+15158,46966*G+21796*z+22205)
def first (G i : Nat) := Balanced.arm G i 1+1

def select (x : Row) (G A k z : Nat) :=
  tap x (Flow.Paths.join (mark G A k) (reach G z))=true

theorem adjusted (h : Room M G) (i : Nat) (l : 0<z) (v : z≤G) :
    let b := bank M G
    let r := first G i
    Flow.state b 0 r=Balanced.weight M i ∧
    Flow.earned b 0 r=scale G*i+G+1 ∧
    fuel b (r+z)=G*(4*i)+G+G := by
  have a := Balanced.cleanDirect (h.2 i).1 (Balanced.complete h i) (Balanced.opSlot h i)
  have b : Balanced.Slot (bank M G) (Balanced.arm G i 1) G (Balanced.adjust G (Balanced.weight M i)) := by
    simpa [Balanced.issue] using Balanced.one h i (j:=1) (by decide)
  rw [show Balanced.base G i+(G+G)=Balanced.arm G i 1 by rw [Balanced.arm,Nat.mul_one]] at a
  have e : 0<Balanced.weight M i := by unfold Balanced.weight;omega
  have t := Balanced.loaded e (h.2 i).2.1 a b
  have r := (Balanced.balance e (h.2 i).2.1 a b z (by omega)).2.2
  rw [if_neg (by omega),show z+1=1+z by omega,←Nat.add_assoc] at r
  exact ⟨t.1,t.2.1,r⟩

theorem offset (t : aligned u M G A i y j) (h : Room M G) (l : 0<z) (v : z≤G) :
    let r := first G i
    Flow.state u j r=Balanced.weight M i ∧
    y+Flow.earned u j r=A*i+G+1 ∧
    fuel u (r+z)=G*(4*i)+G+G := by
  have b : Balanced.base G i≤first G i := by unfold first Balanced.arm;omega
  have d := adjusted h i l v
  obtain ⟨e,f,_,_⟩ := t (first G i) b
  have m := (t (first G i+z) (by omega)).2.2.1
  exact ⟨e.trans d.1,by rw [d.2.1] at f;omega,m.trans d.2.2⟩

private theorem move {m n : Nat} {p q : Int} (a : m=n) (b : p=q) :
    Rule30.run x m p=Rule30.run x n q := by rw [a,b]

theorem incident (t : aligned u M G A i y j) (h : Room M G) (l : 0<z) (v : z≤G) :
    tap x (Flow.Paths.join (mark G A i) (reach G z))=
      Joint.flash x u (first G i+z) (A*i+G+1) := by
  have a := (offset t h l v).2.2
  dsimp only [tap,Flow.Paths.join,mark,beat,Tag.Return.Needle.stamp,reach,
    Joint.flash,Joint.tick,Joint.site]
  rw [(Tag.Return.motion ..).1,(Tag.Return.motion ..).2,a]
  dsimp only [first,Balanced.arm,Balanced.base]
  rw [Nat.add_mul G G,Nat.mul_one]
  apply move <;> omega

theorem charged (h : Room M G) (p : Runs x M G A i) (l : 0<z) (v : z≤G) :
    select x G A i z ↔ z=Balanced.weight M i := by
  obtain ⟨f,n,B,y,j,u,b,rfl,t⟩ := p
  have r := (Joint.allStages b u (Nat.le_add_right (first G i) z)).1
  have e := offset t h l v
  rw [e.2.1,Joint.endAt,e.1] at r
  rw [select,incident t h l v,r,beq_iff_eq,Nat.add_left_cancel_iff]

end Junction

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
