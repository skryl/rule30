import Rule30.ForwardLoomBobbinCloneCheck

/-! Only phase vectors are enumerated. No bound on the length of
a candidate block, or its number of internal shifts, is needed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clone
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 42000000

private theorem grid (a b c d : Digit) : profile [a,b,c,d]=true := by
  have five : ∀r : Digit,r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by decide
  rcases five a with rfl|rfl|rfl|rfl|rfl <;>
    rcases five b with rfl|rfl|rfl|rfl|rfl <;>
      clear five <;> decide +revert +kernel

theorem profiles (s : Tape) (l : s.length≤4) : profile s=true := by
  rcases s with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,w⟩⟩⟩⟩⟩
  · decide +kernel
  · clear l;decide +revert +kernel
  · clear l;decide +revert +kernel
  · clear l;decide +revert +kernel
  · exact grid _ _ _ _
  · simp at l

end Rule30.ForwardLoom.Bobbin.Fifo.Clone
