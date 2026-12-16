import Rule30.FlareBobbinPrefixResult

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Prefix

set_option maxRecDepth 4000
set_option maxHeartbeats 1200000


def shortInput (b : Bool) := ForwardLoom.Bobbin.Fifo.load (records b++[!b])

theorem lastZero :
    HiddenTile.Ivy.Fifo.line ForwardLoom.Bobbin.source (shortInput true) 53=[false] ∧
    HiddenTile.Ivy.Fifo.line ForwardLoom.Bobbin.source (shortInput true) 54=[] := by decide +kernel

theorem missed (n : Nat) :
    (∀ k,HiddenTile.Ivy.Fifo.line ForwardLoom.Bobbin.source (shortInput true) k=[] ↔ 54≤k) ∧
    ¬Column.detects (boardAt n true [false]) := by
  refine ⟨?_,fun h => Bool.noConfusion ((detected ..).mp h)⟩
  intro k
  constructor
  · intro h
    by_cases l : 54≤k
    · exact l
    have e := ForwardLoom.Bobbin.blank _ k (53-k) h
    rw [Nat.add_sub_of_le (by omega),lastZero.1] at e
    contradiction
  intro l
  simpa only [Nat.add_sub_of_le l] using ForwardLoom.Bobbin.blank _ 54 (k-54) lastZero.2

theorem repeatAt (i : Nat) :
    HiddenTile.Ivy.Fifo.line ForwardLoom.Bobbin.source (shortInput false) (63+5*i)=
      [false,false,false,false,true,false,false,false] := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    have h (r : Nat) : HiddenTile.Ivy.Fifo.table ForwardLoom.Bobbin.source (63+5*i+r)=
        HiddenTile.Ivy.Fifo.table ForwardLoom.Bobbin.source (63+r) := by
      apply congrArg ForwardLoom.Bobbin.source.rules
      exact Fin.ext (show (63+5*i+r)%5=(63+r)%5 by omega)
    have g := h 0
    simp only [Nat.add_zero] at g
    iterate 5 rw [HiddenTile.Ivy.Fifo.tick]
    rw [ih,h,h,h,h,g]
    rfl

theorem premature (n : Nat) :
    (∀ k,HiddenTile.Ivy.Fifo.line ForwardLoom.Bobbin.source (shortInput false) k≠[]) ∧
    Column.detects (boardAt n false [true]) := by
  refine ⟨?_,(detected ..).mpr rfl⟩
  intro k h
  have e := ForwardLoom.Bobbin.blank _ k (63+5*k-k) h
  rw [Nat.add_sub_of_le (by omega),repeatAt] at e
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Prefix
