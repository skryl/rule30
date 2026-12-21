import Rule30.BobbinLogicTailPrimeEpochReleaseWest

/-!
Any prescribed period-28 carrier beyond the western program yields
the same period-28 carrier in the initial row. All source assignment
bits are individual pins. The initial receiver is independent of them.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

namespace West
open Rule30.Carrier (Agree)
open Rule30.Commands (Tail)
open Rule30.Transit.West (shift)
open Rule30.Complexity

variable {α : Type}

theorem back {x : Row} {k t : Nat} (n : Nat)
    (h : Tail (Carrier.ray x n) k (t+n)) : Tail x (k+n) t := by
  induction n generalizing k with
  | zero =>
    rw [show Carrier.ray x 0=x by funext i;simp [Carrier.ray,Rule30.run]] at h
    exact h
  | succ n ih =>
    rw [Carrier.add,←Nat.add_assoc] at h
    rw [show k+(n+1)=k+1+n by omega]
    exact ih (Commands.restore h)

theorem phase (r : Formula α) : Carrier.ray Carrier.background (start r)=Carrier.background := by
  have p (k : Nat) : Carrier.ray Carrier.background (4*k)=Carrier.background := by
    induction k with
    | zero => funext i;simp [Carrier.ray,Rule30.run]
    | succ k ih => rw [Nat.mul_succ,Carrier.add,ih,Carrier.cycle]
  rw [show start r=4*(12*count r+106) by unfold start;omega]
  exact p _

theorem west (r : Formula α) {z : Row} {k : Nat} (h : Tail z k 0) (v : α → Bool) :
    Tail (row r z v) (k+start r) 0 := by
  apply back
  intro i l
  have t := h i l
  rw [Commands.edge,Carrier.ray,Int.ofNat_zero,Int.sub_zero,Rule30.run] at t
  rw [reach r z v _ (by omega),marked,if_neg (by omega),t,
    Commands.edge,Nat.zero_add,phase]

theorem east (r : Formula α) (z : Row) (v : α → Bool) (j : Int)
    (h : -delta r<j) : row r z v j=false :=
  Indexed.east v [] r (load r z) (j+delta r) (by omega)

theorem projection (r : Formula α) (f : Bool → Row) (j : Int) :
    (∃p : Positive.Pin α,∀v a, row r (f a) v j=Positive.load v p) ∨
    (∃g : Bool → Bool,∀v a, row r (f a) v j=g a) := by
  by_cases h : -delta r<j
  · exact Or.inl ⟨.z,fun v a => east r (f a) v j h⟩
  obtain ⟨i,e⟩ : ∃i : Nat,j+delta r= -↑i := ⟨(-(j+delta r)).toNat,by omega⟩
  by_cases t : i<boundary [] r
  · obtain ⟨p,c⟩ := pin [] r i t
    refine Or.inl ⟨p,fun v a => ?_⟩
    rw [row,Rule30.Transit.West.shift,e,c]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt t)
  refine Or.inr ⟨fun a => load r (f a) m,fun v a => ?_⟩
  rw [row,Rule30.Transit.West.shift,e,Indexed.west]

end West

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
