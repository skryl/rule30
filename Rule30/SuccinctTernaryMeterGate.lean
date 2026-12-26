import Rule30.SuccinctTernaryMeterSeed

/-!
The count gates new arithmetic at fixed times. Before the true sum
slot, every pulse forces the same three physical bits 010. The first
unsuppressed slot instead tests the new total modulo four. This gives
a delayed OR and two zero-gated predicates on the same continuing orbit.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Meter
open Weight (State)

theorem interim (s : Stream) (j : Nat) :
    State (steps (source s) (69274+137904*j)) (98099+195134*j+1) (hits s j)
      (residue (total (incoming s j) (s j))) := by
  obtain ⟨h,d⟩ := SelectMap.ready (fields s j)
  have a : State (steps (SelectMap.prepare (fields s j)) 12) 36 0 2 := ⟨rfl,h⟩
  have t := Weight.cross (digit s j) (by decide) a d
  rw [Nat.zero_add,show cost j+hits s j+5772=cost j+5772+hits s j by omega] at t
  have m : State (steps (steps (SelectMap.prepare (fields s j)) 12) (12*(cost j+5772))) (36+(195134*j+98064)) (hits s j) (residue (total (incoming s j) (s j))) := Weight.State.delay ⟨t.1,t.2⟩
  rw [←steps_add,show 12+12*(cost j+5772)=2+(69274+137904*j) by unfold cost;omega,
    steps_add _ 2,←SelectMap.warm,show 36+(195134*j+98064)=98099+195134*j+1 by omega] at m
  apply transfer (by omega) m
  apply Machine.Fixed.tickSame
  intro i hi
  exact (early s j i (by omega)).symm

def gate (s : Stream) (j q t : Nat) :=
  let n := 69274+137904*j+12*q+t
  Rule30.run (start s) n (↑n-↑(98099+195134*j:Nat))

theorem alongGate (s : Stream) (j q t : Nat) :
    gate s j q t=steps (steps (steps (source s) (69274+137904*j)) (12*q)) t
      (98099+195134*j) := by
  rw [←steps_add,←steps_add,←RingScan.run_eq]
  simp only [gate,start,atTime,Cascade.frame,Int.zero_add,Nat.add_assoc]

theorem suppress (s : Stream) (j q : Nat) (l : q<hits s j) :
    gate s j q 2=false ∧ gate s j q 3=true ∧ gate s j q 4=false := by
  have h := (interim s j).pulses
  rw [show hits s j=q+(1+(hits s j-q-1)) by omega] at h
  have m : Mark (steps (steps (source s) (69274+137904*j)) (12*q)) (98099+195134*j+1)
      (stack 1).reverse := ⟨h.split.2.split.1.future⟩
  rw [alongGate,alongGate,alongGate,Field.extract m 2 (q:=.cold) (by decide +kernel),
    Field.extract m 3 (q:=.hot) (by decide +kernel),Field.extract m 4 (q:=.warm) (by decide +kernel)]
  exact ⟨rfl,rfl,rfl⟩

theorem emit (s : Stream) (j : Nat) :
    let q := hits s j
    let n := total (incoming s j) (s j)
    gate s j q 2=decide (n%4=0) ∧ gate s j q 3=answer s j ∧
      gate s j q 4=decide (n%4=2) := by
  have m := (interim s j).marker
  have e : gate s j (hits s j) 3=answer s j := by
    unfold gate
    rw [show 69274+137904*j+12*hits s j+3=69277+137904*j+12*hits s j by omega]
    exact sum s j
  dsimp only
  rw [e,alongGate,alongGate]
  have b : ∀ n : Nat,n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by intro n;omega
  unfold residue at m
  rcases b (total (incoming s j) (s j)) with h|h|h|h <;> rw [h] at m ⊢
  · rw [Field.extract m 2 (q:=.hot) rfl,Field.extract m 4 (q:=.warm) rfl]
    exact ⟨rfl,rfl,rfl⟩
  · rw [Field.extract m 2 (q:=.cold) rfl,Field.extract m 4 (q:=.cold) rfl]
    exact ⟨rfl,rfl,rfl⟩
  · rw [Field.extract m 2 (q:=.cold) rfl,Field.extract m 4 (q:=.hot) rfl]
    exact ⟨rfl,rfl,rfl⟩
  · rw [Field.extract m 2 (q:=.cold) rfl,Field.extract m 4 (q:=.warm) rfl]
    exact ⟨rfl,rfl,rfl⟩

theorem select (s : Stream) (j q : Nat) (l : q≤hits s j) :
    let n := total (incoming s j) (s j)
    gate s j q 2=decide (q=hits s j ∧ n%4=0) ∧
    gate s j q 3=(decide (q<hits s j) || answer s j) ∧
    gate s j q 4=decide (q=hits s j ∧ n%4=2) := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · subst q
    simpa using emit s j
  simpa [Nat.ne_of_lt e,e] using suppress s j q e

theorem fixed (s : Stream) (j : Nat) :
    let n := total (incoming s j) (s j)
    gate s j 0 2=decide (hits s j=0 ∧ n%4=0) ∧
    gate s j 0 3=(decide (0<hits s j) || answer s j) ∧
    gate s j 0 4=decide (hits s j=0 ∧ n%4=2) := by
  simpa [eq_comm (a:=0)] using select s j 0 (Nat.zero_le _)

end Meter
end Rule30.Succinct.Ternary
