import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedWire

/-!
The active wire enables a fixed chase. Its arrival and the next
visit agree with those of the balanced observer, with no measurement
of opcode length.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 2300
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Flow.Paths (Point)

variable {M : Machine} {G d i k t m : Nat} {l : Option Nat} {x : Row} {u p : Point}

def switched (x : Row) (G d : Nat) (l : Option Nat) (k t m : Nat) (u : Point) :=
  let a := l.getD d
  opening x G k ∧ triggered x G k l ∧
    chase G d a k t=marker G d a m ∧ relay x G d a m u

def alarmAt (x : Row) (G : Nat) := ∃k, opening x G k ∧ triggered x G k none

def cables (M : Machine) (G : Nat) (s : List (Option Nat)) :=
  (∀i, linePort M i∈s) ∧ ∀l∈s,bounded G l

theorem compiled {m : Nat} (u : Two.Ray.Table m) :
    cables (Two.Residue.compile u) (Charged.scale (Two.Residue.compile u).d) (channels m) :=
  ⟨covers u,fun _ => allBounded u⟩

theorem halted (h : Room M G) (f : Active x M G i) :
    alarmAt x G ↔ M.done i := by
  simp only [alarmAt,found h f,exists_eq_left,haltPort h f]

theorem routed (h : Room M G) (f : Active x M G i) (v : bounded G l) :
    switched x G M.d l k t m u ↔
      k=i ∧ l=linePort M i ∧ t=i ∧ m=i ∧
      u=prize G M.d (Charged.line M i).a i (M.next i) := by
  dsimp only [switched]
  rw [found h f]
  by_cases e : k=i
  · subst k
    rw [selected h f v]
    by_cases c : l=linePort M i
    · subst l
      rw [coefficient,contact (positive h) M.pos (stride h i)]
      by_cases y : m=i
      · subst m
        rw [released h f]
        simp only [true_and,and_true,eq_comm (a:=t)]
      simp [y,Ne.symm y]
    simp [c]
  simp [e]

/-- Independently armed lanes. No query uses the level of another
wire. The dormant lanes have no role after the single active low. -/
def connect (x : Row) (G d : Nat) (s : List (Option Nat)) (p : Point) :=
  ∃l∈s,∃k t m u b c y v z w,
    let a := l.getD d
    switched x G d l k t m u ∧
    guide G d k c=beacon G d b ∧
    signal G d u y=rack G d a m v ∧
    follower G d a m v z=main G d b w ∧
    p=main G d b w

theorem coincides (h : Room M G) (f : Active x M G i) {s : List (Option Nat)}
    (b : cables M G s) :
    connect x G M.d s p ↔ route x G M.d p := by
  constructor
  · rintro ⟨l,j,k,t,m,u,z,c,y,v,r,w,q,a,e,g,p₁⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := (routed h f (b.2 _ j)).mp q
    rw [coefficient] at e g
    refine ⟨_,_,_,_,_,_,_,_,_,_,_,(steered h f).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩,
      a,?_,?_,p₁⟩
    · rw [(Charged.order M _).1];exact e
    rw [(Charged.order M _).1];exact g
  rintro ⟨k,j,t,m,u,z,c,y,v,r,w,q,a,e,g,p₁⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := (steered h f).mp q
  rw [(Charged.order M _).1] at e g
  refine ⟨_,b.1 _,_,_,_,_,_,_,_,_,_,_,(routed h f (fits h _)).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩,
    a,?_,?_,p₁⟩
  · rw [coefficient];exact e
  rw [coefficient];exact g

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
