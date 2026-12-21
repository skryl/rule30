import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseInitial

/-!
The two command cells are literal even after the common two-tick
shift. Every other initial site is independent of both operands
and contains a constant or a single literal of the formula data.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Release
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j k l m r t : Nat} {b d u : Bool}

namespace Initial
open Rule30.Complexity
open Rule30.Pulse.Five (Formula)
open Positive (Pin)
variable {α : Type} {f : Bool}

def selector (u : Tally.Program α) (r : Formula α) : Int :=
  -↑(wall (program u r)+560:Nat)
def target (u : Tally.Program α) (r : Formula α) : Int :=
  -↑(wall (program u r)+561:Nat)

private theorem last : ∀d f,
    fillTrace Switch.two (stock d f Switch.zero) 559=true ∧
    fillTrace Switch.two (stock d f Switch.zero) 560=d ∧
    fillTrace Switch.two (stock d f Switch.zero) 561=f := by decide +kernel

theorem finite (a : α → Bool) (u : Tally.Program α) (r : Formula α) (d f : Bool)
    (z : Int) (h : z≤ -↑(width (program u r)) ∨ 0<z) : board a u r d f z=false := by
  rw [board,RingScan.row]
  split
  · rfl
  rw [clip,Rec.concat,if_neg (by omega)]
  rfl

private theorem inside (a : α → Bool) (u : Tally.Program α) (r : Formula α) (d f : Bool)
    (j : Nat) (l : j<width (program u r)) :
    board a u r d f (-↑j)=steps (seed a (program u r) d f) 2 j := by
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,show (j:Int).toNat=j by omega,
    clip,Rec.concat,if_pos l]

private theorem rear (a : α → Bool) (u : Tally.Program α) (r : Formula α) (d f : Bool)
    (j : Nat) (l : j<562) :
    board a u r d f (-↑(wall (program u r)+j:Nat))=
      fillTrace Switch.two (stock d f Switch.zero) j := by
  rw [inside _ _ _ _ _ _ (by unfold width;omega)]
  exact congrFun (Setup.tail a (program u r) (pad (program u r)) (stock d f Switch.zero)) j

theorem input (a : α → Bool) (u : Tally.Program α) (r : Formula α) (d f : Bool) :
    board a u r d f (selector u r)=d ∧ board a u r d f (target u r)=f := by
  rw [selector,target,rear _ _ _ _ _ _ (by decide),rear _ _ _ _ _ _ (by decide)]
  exact (last d f).2

private theorem wire (u : Tally.Program α) (r : Formula α) (z : Int)
    (l : z≠selector u r) (m : z≠target u r) :
    ∃q : Pin α,∀a d f,board a u r d f z=Positive.load a q := by
  by_cases e : z≤ -↑(width (program u r)) ∨ 0<z
  · exact ⟨.z,fun a d f => finite a u r d f z e⟩
  obtain ⟨i,rfl⟩ : ∃i : Nat,z= -↑i := ⟨(-z).toNat,by omega⟩
  by_cases h : i<wall (program u r)
  · obtain ⟨q,g⟩ := Setup.wire (program u r) (pad (program u r)) i h
    refine ⟨q,fun a d f => ?_⟩
    rw [inside _ _ _ _ _ _ (by omega)]
    exact g a _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  unfold selector at l
  unfold target at m
  unfold width at e
  have c : j≤559 := by omega
  by_cases y : j=559
  · subst j
    exact ⟨.o,fun a d f => (rear a u r d f 559 (by decide)).trans (last d f).1⟩
  have g (a : α → Bool) (d f : Bool) :
      board a u r d f (-↑(wall (program u r)+j:Nat))=fillTrace Switch.two panel.testBit j := by
    rw [rear _ _ _ _ _ _ (by omega)]
    exact fillLocalMany (n:=559) (fun _ h => if_pos h) _ _ (by omega)
  cases q : fillTrace Switch.two panel.testBit j
  · exact ⟨.z,fun a d f => (g a d f).trans q⟩
  exact ⟨.o,fun a d f => (g a d f).trans q⟩

theorem projection (u : Tally.Program α) (r : Formula α) :
    ∃q : Int → Pin α,∀a d f z,board a u r d f z=
      if z=selector u r then d else if z=target u r then f else Positive.load a (q z) := by
  have e (z : Int) : ∃q : Pin α,∀a d f,board a u r d f z=
      if z=selector u r then d else if z=target u r then f else Positive.load a q := by
    by_cases h : z=selector u r
    · subst z
      exact ⟨.z,fun a d f => by rw [if_pos rfl];exact (input a u r d f).1⟩
    by_cases l : z=target u r
    · subst z
      exact ⟨.z,fun a d f => by rw [if_neg h,if_pos rfl];exact (input a u r d f).2⟩
    obtain ⟨q,g⟩ := wire u r z h l
    exact ⟨q,fun a d f => by rw [if_neg h,if_neg l];exact g a d f⟩
  exact ⟨fun z => Classical.choose (e z),fun a d f z => Classical.choose_spec (e z) a d f⟩

end Initial
end Field.Pair.Prime.SixPulse.Command.Release

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
