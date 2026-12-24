import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJunctionJoint

/-!
A command bit, a PLUS pulse and a payment bit uniquely identify
one bounded triple. No quotient, residue or successor is supplied.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Junction
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded channels weight payment)
open Flow.Paths (Point tap localStep)

variable {M : Machine} {x : Row} {G d A i k z w : Nat} {l : Option Nat} {b : Bool}

def rate (G d : Nat) (b : Bool) := if b then Dispatch.charge G else pace G d
def Live (x : Row) (M : Machine) (G i : Nat) (b : Bool) :=
  if b then x=Dispatch.start M G i else repeatable x M G i

def armed (x : Row) (G d : Nat) (b : Bool) (k : Nat) (l : Option Nat) :=
  (b=true ∨ trigger x G d k) ∧ command x G (rate G d b) k l

def fields (x : Row) (G d : Nat) (b : Bool) (k : Nat) (l : Option Nat) (z w : Nat) :=
  armed x G d b k l ∧ select x G (rate G d b) k z ∧ fee x G (rate G d b) k z w

def alarm (x : Row) (G d : Nat) (b : Bool) := ∃k,armed x G d b k none

theorem runs (h : Room M G) (g : 2≤G) (f : Live x M G i b) : Runs x M G (rate G M.d b) i := by
  cases b
  · exact resumes f
  change x=Dispatch.start M G i at f
  subst x
  exact starts h g i

theorem activated (h : Room M G) (g : 2≤G) (f : Live x M G i b) (r : bounded G l) :
    armed x G M.d b k l ↔ k=i ∧ l=linePort M i := by
  cases b
  · change repeatable x M G i at f
    simp only [armed,Bool.false_eq_true,false_or,located h f,rate,if_false]
    by_cases e : k=i
    · subst k;rw [instruction h (resumes f) r]
    simp only [e,false_and]
  change x=Dispatch.start M G i at f
  subst x
  simp only [armed,true_or,true_and]
  exact Dispatch.unique h g i k r

theorem decoded (h : Room M G) (g : 2≤G) (f : Live x M G i b) (r : bounded G l)
    (u : 0<z) (v : z≤G) (y : w<G) :
    fields x G M.d b k l z w ↔
      k=i ∧ l=linePort M i ∧ z=Balanced.weight M i ∧ w=payment M i := by
  have p := runs h g f
  rw [fields,activated h g f r]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,e,t⟩
    obtain rfl := (charged h p u v).mp e
    exact ⟨rfl,rfl,rfl,(paid h p y).mp t⟩
  rintro ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨⟨rfl,rfl⟩,(charged h p u v).mpr rfl,(paid h p y).mpr rfl⟩

theorem stops (h : Room M G) (g : 2≤G) (f : Live x M G i b) :
    alarm x G M.d b ↔ M.done i := by
  simp only [alarm,activated h g f (show bounded G none from Balanced.positive h),
    exists_eq_left,eq_comm (a:=none),Balanced.optionData]

end Junction

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
