import Rule30.MiniLate

/-!
The same target receives two writes. Its first output can be
replaced by any bit in a diagnostic copy. Much later, changing both
new controls still applies the same nonlinear operation to the
persisting first output.
-/
namespace Rule30.Diagonal.Packets.Mini.Contact
open Ground (right)
open Packet

theorem early (x h d : Bool) :
    right (loaded x h d) 25 (-25736) = (d ^^ h) := by
  have a : (evolve (packed x h) 25).testBit 0 = right (pair x h) 25 (-25736) :=
    after (ready x h) 25 (m:=1) (by decide) 0 (by decide)
  rw [loaded,difference,pending,← a]
  cases x <;> cases h <;> cases d <;> decide +kernel

theorem restored_target (x h d : Bool) :
    right (loaded x h d) 17968 (-25736) = right (loaded x h d) 25 (-25736) := by
  have a : (beforeWindow x h).testBit 0 = right (pair x h) 17968 (-25736) :=
    before_gate x h 0 (by decide)
  rw [early,loaded,difference,pending,← a]
  cases x <;> cases h <;> cases d <;> decide +kernel

theorem first_update (x h d : Bool) :
    right (loaded x h d) 23 (-25736) = d ∧ right (loaded x h d) 24 (-25736) = !d ∧
    right (loaded x h d) 25 (-25736) = (d ^^ h) := by
  have a : (evolve (packed x h) 23).testBit 0 = right (pair x h) 23 (-25736) :=
    after (ready x h) 23 (m:=1) (by decide) 0 (by decide)
  have b : (evolve (packed x h) 24).testBit 0 = right (pair x h) 24 (-25736) :=
    after (ready x h) 24 (m:=1) (by decide) 0 (by decide)
  rw [early,loaded,difference,difference,pending,← a,← b]
  cases x <;> cases h <;> cases d <;> decide +kernel

theorem late (x h d : Bool) :
    right (loaded x h d) 17969 (-25736) = !(d ^^ h) := by
  have a : (window x h).testBit 0 = right (pair x h) 17969 (-25736) :=
    at_gate x h 0 (by decide)
  rw [loaded,difference,pending,← a]
  cases x <;> cases h <;> cases d <;> decide +kernel

/-- Change only the initial write at tick 25 and wait for the next
operation. The two later controls still contain x and h. -/
def waitFor (x h d f : Bool) :=
  right (Forward.put (right (loaded x h d) 25) (-25736) f) 17944

def reprogram (v : Row) (u b : Bool) :=
  Forward.put (Forward.put v (-25685) u) (-25721) b

theorem wait_bit (x h d f : Bool) : waitFor x h d f (-25736) = !f := by
  rw [waitFor,difference,← Ground.add,show 25+17944=17969 by decide,late,early]
  cases d <;> cases h <;> cases f <;> rfl

theorem wait_other (x h d f : Bool) (j : Int) (hj : -25736<j) :
    waitFor x h d f j = right (pair x h) 17969 j := by
  rw [waitFor,off hj,← Ground.add,loaded,off hj]

theorem controls (x h d f : Bool) :
    waitFor x h d f (-25685) = x ∧ waitFor x h d f (-25721) = h := by
  have a : (window x h).testBit 51 = right (pair x h) 17969 (-25685) :=
    at_gate x h 51 (by decide)
  have b : (window x h).testBit 15 = right (pair x h) 17969 (-25721) :=
    at_gate x h 15 (by decide)
  rw [wait_other _ _ _ _ _ (by decide),wait_other _ _ _ _ _ (by decide),← a,← b]
  cases x <;> cases h <;> decide

theorem wait_window (x h d f : Bool) :
    Has (waitFor x h d f) (-25736) 73 (Forward.Cert.edit (window x h) 0 (!f)) := by
  have a := Forward.Cert.edited (at_gate x h) 0 (!f)
  intro i hi
  rw [a i hi,Forward.put]
  by_cases e : i=0
  · subst i
    rw [if_pos rfl,show (-25736:Int)+↑(0:Nat)= -25736 by decide,wait_bit]
  rw [if_neg (by omega),wait_other _ _ _ _ _ (by omega)]

private def inputs (x h f u b : Bool) :=
  Forward.Cert.edit (Forward.Cert.edit (Forward.Cert.edit (window x h) 0 (!f)) 51 u) 15 b

private theorem checked (x h f u b : Bool) :
    (evolve (inputs x h f u b) 36).testBit 0 = (f ^^ ((!u) && b)) := by
  decide +revert +kernel

theorem reuse (x h d f u b : Bool) :
    right (reprogram (waitFor x h d f) u b) 36 (-25736) = (f ^^ ((!u) && b)) := by
  have a := Forward.Cert.edited (Forward.Cert.edited (wait_window x h d f) 51 u) 15 b
  have w : Has (reprogram (waitFor x h d f) u b) (-25736) 73 (inputs x h f u b) := a
  have z : (evolve (inputs x h f u b) 36).testBit 0 =
      right (reprogram (waitFor x h d f) u b) 36 (-25736) :=
    after w 36 (m:=1) (by decide) 0 (by decide)
  exact z.symm.trans (checked _ _ _ _ _)

theorem direct (x h d : Bool) :
    let v := right (loaded x h d) 17969
    v (-25685) = x ∧ v (-25721) = h ∧
    v (-25736) = !(right (loaded x h d) 25 (-25736)) ∧
      right v 36 (-25736) =
        (right (loaded x h d) 25 (-25736) ^^ ((!x) && h)) := by
  have c := controls x h d (d ^^ h)
  rw [wait_other _ _ _ _ _ (by decide),wait_other _ _ _ _ _ (by decide)] at c
  dsimp only
  rw [late,early,← Ground.add,show 17969+36=18005 by decide,(product _ _ _).second_write]
  refine ⟨?_,?_,rfl,?_⟩
  · rw [loaded,off (by decide)];exact c.1
  · rw [loaded,off (by decide)];exact c.2
  cases x <;> cases h <;> cases d <;> rfl

end Rule30.Diagonal.Packets.Mini.Contact
