import Rule30.BobbinRelayRailTwinStageTurnGatedDoubleRead

/-!
An exact single-site debit line. After one legal conditional
subtraction its next sample tests the updated count for zero.
This readout does not feed the answer into a further operation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def test (y : Row) (k : Nat) :=
  Rule30.run y (1663+1365*k) (-294-593*↑k)

variable {x : Tape} {n i j k : Nat} {a : Bool} {f : Program}

theorem testEq (x : Tape) (n k : Nat) :
    test (config x n) k=probe (steps x 313) (n+407) k := by
  rw [probe,←steps_add,←run_eq,test,translate]
  dsimp only [atTime,Cascade.frame]
  rw [Int.zero_add]
  congr 1 <;> omega

namespace Loaded

theorem first (p : Loaded x n i j a (stock f 0)) :
    ((∀r<k,test (config x n) r=true) ∧ test (config x n) k=false) ↔
      Legal (Rear.value i j) f k ∧ ¬Legal (Rear.value i j) f (k+1) := by
  simp only [testEq]
  rw [p.both.2.firstLow]
  apply and_congr_right
  intro l
  constructor
  · exact fun b v => b (v k (by omega))
  intro b h
  apply b
  intro r u
  by_cases e : r=k
  · subst r;exact h
  exact l _ (by omega)

theorem switch (p : Loaded x n i j a (stock Rear.direction 0)) :
    ((∀r<k,test (config x n) r=true) ∧ test (config x n) k=false) ↔ j≠0 ∧ k=i := by
  rw [p.first,Rear.validity,Rear.validity]
  omega

theorem spend (p : Loaded x n i j a (stock (Rear.conditional false) 0)) :
    ((∀r<k,test (config x n) r=true) ∧ test (config x n) k=false) ↔
      k+Rear.cost j=i+1 := by
  rw [p.first,Rear.validConditional,Rear.validConditional]
  omega

theorem second (p : Loaded x n i j a (stock (Rear.conditional false) 0))
    (l : Rear.cost j≤i) :
    test (config x n) 0=true ∧
    Seen x 1678 (n+2365) ⟨i-Rear.cost j,true⟩ ∧
    (test (config x n) 1=false ↔ i-Rear.cost j=0) := by
  have h := (Rear.validConditional i j 1).mpr (by omega)
  have z (r : Nat) (v : r<1) : test (config x n) r=true := by
    rw [testEq]; exact p.both.2.earlier.mp h r v
  have w := p.physical h
  rw [show 1=0+1 by decide,Rear.modified] at w
  refine ⟨z _ (by decide),w,?_⟩
  have e := p.spend (k:=1)
  constructor
  · intro b
    have := e.mp ⟨z,b⟩
    omega
  intro g
  exact (e.mpr (by omega)).2

theorem retain (p : Loaded x n i j a (stock (Rear.conditional true) 0))
    (l : Rear.cost j≤i) (k : Nat) :
    test (config x n) k=true ∧
    Seen x (313+1365*(k+1)) (n+407+1958*(k+1)) ⟨i-Rear.cost j,true⟩ := by
  have h : Legal (Rear.value i j) (Rear.conditional true) (k+1) := by
    intro r _
    apply Classical.byContradiction
    intro v
    have b := (Value.bad _ _).mp v
    cases r with
    | zero => cases j <;> simp [Rear.value,Rear.cost,stateAt] at l b <;> omega
    | succ r => simp [Rear.conditional] at b
  rw [testEq]
  refine ⟨p.both.2.earlier.mp h k (by omega),?_⟩
  have e := p.physical h
  rw [Rear.modified] at e
  exact e

end Loaded

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
