import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismEvidence

/-!
Composition of nonempty physical paths and the single transition rule.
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

variable {d c : Nat} {u v w : Mode} {m : Move} {x : Row} {p q r : Point}
variable {s : State} {a b : Bool}

def Leg (x : Row) (d c : Nat) (u : Mode) (p : Point) (v : Mode) (q : Point) :=
  ∀s,Here c u p s → ∃s',Route (turn x c) d s s' ∧ Here c v q s'

def Path (x : Row) (d c : Nat) (u : Mode) (p : Point) (v : Mode) (q : Point) :=
  (u=v ∧ p=q) ∨ Leg x d c u p v q

theorem Leg.follow (z : Leg x d c u p v q) (y : Leg x d c v q w r) :
    Leg x d c u p w r := by
  intro s g
  obtain ⟨s',e,t⟩ := z _ g
  obtain ⟨s'',a,b⟩ := y _ t
  exact ⟨s'',.thenGo e a,b⟩

theorem Leg.path (z : Leg x d c u p v q) (y : Path x d c v q w r) :
    Leg x d c u p w r := by
  rcases y with ⟨rfl,rfl⟩|y
  · exact z
  exact z.follow y

theorem Path.link (z : Path x d c u p v q) (y : Leg x d c v q w r) :
    Leg x d c u p w r := by
  rcases z with ⟨rfl,rfl⟩|z
  · exact y
  exact z.follow y

def delta (m : Move) := Tandem.point 3 m.r m.t

theorem plain (c : Nat) (r t i j : Nat) :
    Flow.Paths.join (Flow.Paths.join (pivot c) (Tandem.point 3 r t)) (Tandem.point 3 i j)=
      Flow.Paths.join (pivot c) (Tandem.point 3 (r+i) (t+j)) := by
  rw [Balanced.associating]
  simp [Flow.Paths.join,Tandem.point,Nat.mul_add]

theorem single (z : 882≤d) (e : select d a b u=some m)
    (h : ∀s,Here c u p s → sense (turn x c) s=(a,b)) :
    Leg x d c u p m.out (Flow.Paths.join p (delta m)) := by
  have y := sized z e
  intro s g
  have read := h s g
  obtain ⟨r,t,rfl,l,rfl⟩ := g
  refine ⟨picture m.out (r+m.r) (t+m.t),.one ?_,r+m.r,t+m.t,?_,?_,rfl⟩
  · rw [step,read,decision]
    have h₁ : select d (a,b).1 (a,b).2 (picture u r t).ctrl.mode=some m := e
    rw [h₁,transported l y]
    rfl
  · exact plain ..
  have := y.1
  omega

theorem transfer (z : 882≤d) (e : select d a b u=some m)
    (h : ∀s,Here c u p s → sense (turn x c) s=(a,b))
    (l : Flow.Paths.join p (delta m)=q) :
    Leg x d c u p m.out q := by
  rw [←l]
  exact single z e h

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
