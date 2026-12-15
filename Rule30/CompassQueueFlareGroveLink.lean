import Rule30.CompassQueueFlareGroveBits

/-! A correspondence of entire prefixes through the first
mark, with an infinite active run on the negative branch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)
open Bell.Crest.Scan.Relay (tape Fault FaultAt Form FirstMark Clear scale size)
open Cut.Double (testAt deadline)

variable {d e i j k : Nat} {w v : Word}

theorem firstBit (d i : Nat) (v : Word) :
    let w := padded i (true::v)
    FaultAt (head w) (fields d w++[true]) i := by
  dsimp only
  constructor
  · rw [bit,padded,List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self]
    rfl
  intro j l
  rw [bit,padded,List.getElem?_append_left (by simpa using l),
    List.getElem?_eq_getElem (by simpa using l),List.getElem_replicate]
  simp

theorem counterpart (h : (padded i (true::v)).length=2^d) :
    FirstMark (pack d (padded i (true::v))) (3*(base d+i)+1) := by
  have f := Bell.Crest.Scan.Relay.generated _ _ _ (firstBit d i v)
  rw [count h] at f
  exact f

theorem clean (d j : Nat) : (dark d)[j]?≠some true := by
  by_cases l : j<(dark d).length
  · unfold dark at l ⊢; rw [List.getElem?_eq_getElem l,List.getElem_replicate];simp
  rw [List.getElem?_eq_none (by omega)]
  simp

theorem circulating (d j : Nat) :
    Flare.Relay.Active (Flare.Relay.atStep (pack d (dark d)) j) := by
  have c (i : Nat) := mt (bit d (dark d) i).mp (clean d i)
  have a : head (dark d)=false := Bool.eq_false_iff.mpr (c 0)
  have b : Clear (fields d (dark d)++[true]) := fun i => c (i+1)
  rw [pack,a]
  exact Bell.Crest.Scan.Relay.endless _ _ b j

theorem matched (h : w.length=2^d) :
    ((∀ j, Active (atStep (input d w) j)) ∧
      ∀ k, Flare.Relay.Active (Flare.Relay.atStep (pack d w) k)) ∨
    ∃ i, i<2^d ∧ First (input d w) (stepAt (base d+i)) ∧
      FirstMark (pack d w) (3*(base d+i)+1) := by
  rcases split w with c|⟨i,v,rfl⟩
  · rw [h] at c
    rw [show w=dark d from c]
    exact .inl ⟨negative d,circulating d⟩
  exact .inr ⟨i,by simp [padded] at h;omega,positive _ _ _ h,counterpart h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
