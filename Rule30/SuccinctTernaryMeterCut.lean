import Rule30.SuccinctTernaryMeterCycle

/-!
At field seventeen the arithmetic marker has label two exactly for
an outgoing carry of two. Every preceding pulse is low at offset two.
An ordinary cell therefore recognizes an unmasked carry of two, even
on the blank suffix. The increment and next record follow unchanged.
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

def cut : Script Index := front ++ refineA ++ [(.perm,.x 1),(.low,.z)]
def finishCut : Script Index := [(.perm,.z),(.low,.z)]
def partialCut (r : Value) := test ++ SelectMap.layout r cut
def heads (s : Stream) (j : Nat) := blocks s j ++ partialCut (s j)
def label (c : Fin 3) (r : Value) := SelectMap.execute r cut (state c)

theorem cutSize : SelectMap.width cut=156346 ∧ SelectMap.charge cut=9214 := by decide +kernel

theorem cutBit (c : Fin 3) (r : Value) :
    (pattern (label c r))[2]?.map Carry.bit=some (decide (out c r=2)) := by
  have p : ∀c : Fin 3,∀a b d : Bool,let r := triple a b d
      (pattern (label c r))[2]?.map Carry.bit=some (decide (out c r=2)) := by decide +kernel
  have e : triple (r 0) (r 1) (r 2)=r := by
    funext i
    have l : ∀i : Index,i=0 ∨ i=1 ∨ i=2 := by decide
    rcases l i with e|e|e <;> rw [e] <;> rfl
  have h := p c (r 0) (r 1) (r 2)
  rw [e] at h
  exact h

theorem widthCut (s : Stream) (j : Nat) : span (heads s j)=195134*j+165258 := by
  rw [heads,span_append,count,partialCut,span_append,leadSize,SelectMap.span_eq,cutSize.1]

theorem earlyCut (s : Stream) (j i : Nat) (h : i<36+195134*j+165258) :
    source s i=SelectMap.seed (heads s j) i := by
  have e : blocks s (j+1)=heads s j ++ (SelectMap.layout (s j) finishCut ++ bump) := by
    rw [blocks,group,show record=cut++finishCut by rfl,joinLayout,heads,partialCut]
    simp only [List.append_assoc]
  rw [full s (j+1) i (by omega),e,SelectMap.seed,SelectMap.seed,Rec.concat,Rec.concat]
  split
  · rfl
  rw [Switch.load_append]
  exact Switch.load_early _ _ _ _ (by rw [widthCut];omega)

theorem cutPanel (s : Stream) (j : Nat) :
    Trio.Panel (pattern 2) (pattern (label (incoming s j) (s j)))
      (tape (heads s j)) (195134*j+165258) (cost j+hits s j+9732) := by
  have b := SelectMap.panel (s j) cut (state (incoming s j))
  rw [cutSize.1,cutSize.2] at b
  exact joinPanels (arrival s j) (joinPanels (watch _) b)

theorem cutState (s : Stream) (j : Nat) :
    State (steps (source s) (116794+137904*j)) (165293+195134*j+1) (hits s j)
      (label (incoming s j) (s j)) := by
  obtain ⟨h,d⟩ := SelectMap.ready (heads s j)
  have a : State (steps (SelectMap.prepare (heads s j)) 12) 36 0 2 := ⟨rfl,h⟩
  have t := Weight.cross (cutPanel s j) (by decide) a d
  rw [Nat.zero_add,show cost j+hits s j+9732=cost j+9732+hits s j by omega] at t
  have m : State (steps (steps (SelectMap.prepare (heads s j)) 12) (12*(cost j+9732)))
      (36+(195134*j+165258)) (hits s j) (label (incoming s j) (s j)) :=
    Weight.State.delay ⟨t.1,t.2⟩
  rw [←steps_add,show 12+12*(cost j+9732)=2+(116794+137904*j) by unfold cost;omega,
    steps_add _ 2,←SelectMap.warm,show 36+(195134*j+165258)=165293+195134*j+1 by omega] at m
  apply transfer (by omega) m
  apply Machine.Fixed.tickSame
  intro i hi
  exact (earlyCut s j i (by omega)).symm

end Meter
end Rule30.Succinct.Ternary
