import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedCable

/-!
All visits use the same six physical outputs. One panel suffices
for the complete fixed two-counter interpreter, with the external
markers still responsible for the relative positions of visits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 2300
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Rule30.DoubleRelay.Bobbin
open Flow.Paths (Point)

variable {M : Machine} {G d i k m : Nat} {x : Row} {p : Point} {s : List (Option Nat)}

inductive VisitOn (s : List (Option Nat)) : Row → Nat → Nat → Nat → Point → Prop
  | initial {x G d} : VisitOn s x G d 0 (0,0)
  | next {x G d k p q} : connect x G d s p →
      VisitOn s (Flow.Relay.move x p) G d k q →
      VisitOn s x G d (k+1) (Flow.Paths.join p q)

def externalAlarm (s : List (Option Nat)) (x : Row) (G d : Nat) :=
  ∃k p,VisitOn s x G d k p ∧ alarmAt (Flow.Relay.move x p) G

theorem sameVisits (h : Room M G) (f : Active x M G i) (b : cables M G s) :
    VisitOn s x G M.d k p ↔ Visit x G M.d k p := by
  induction k generalizing i x p with
  | zero =>
    constructor
    · intro v;cases v;exact .first
    intro v;cases v;exact .initial
  | succ k ih =>
    constructor
    · intro v
      cases v with
      | next w z =>
        have r := (coincides h f b).mp w
        exact .next r ((ih (returned h f r).2).mp z)
    intro v
    cases v with
    | next w z =>
      exact .next ((coincides h f b).mpr w) ((ih (returned h f w).2).mpr z)

theorem equivalent (h : Room M G) (f : Active x M G i) (b : cables M G s) :
    externalAlarm s x G M.d ↔ Halts M.next M.done i := by
  simp only [externalAlarm,sameVisits h f b]
  constructor
  · rintro ⟨k,p,w,v⟩
    exact ⟨k,(halted h (invariant h f w).2).mp v⟩
  rintro ⟨k,t⟩
  obtain ⟨p,w⟩ := total h f k
  exact ⟨k,p,w,(halted h (invariant h f w).2).mpr t⟩

theorem six {m : Nat} (u : Two.Ray.Table m) (c : Two.Ray.State m)
    (f : Active x (Two.Residue.compile u) (Charged.scale (Two.Residue.compile u).d)
      (Two.Residue.encode c)) :
    externalAlarm (channels m) x (Charged.scale (Two.Residue.compile u).d)
      (Two.Residue.compile u).d ↔ Halts (Two.step u) (Two.stopped u) c :=
  (equivalent (spacious u) f (compiled u)).trans (Two.Residue.equivalent u c).symm

def panel := [none,some 1438,some 2157,some 4314,some 8628,some 12942]

theorem panelShape :
    channels (Two.Quotient.layout Universal.alphabet Universal.interpreter).length=panel := by
  have a : (Two.Quotient.layout Universal.alphabet Universal.interpreter).length+1=719 :=
    Universal.size_eq
  rw [channels,a]
  rfl

theorem selectedCorrect (p : Two.CM.Table) (s : Two.CM.State) :
    externalAlarm panel (rowAt (Charged.instanceCode p s)) Charged.budget Charged.radix ↔
      Two.CM.Terminates p s := by
  rw [←panelShape]
  have y := six Universal.program
    ⟨Universal.entry, Charged.instanceCode p s, 0⟩ (loads (Charged.instanceCode p s))
  exact y.trans ((interpreter _).symm.trans (correct p s))

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
