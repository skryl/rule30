import Rule30.DualCore

/-!
The second half of each update produces a forty-cell word. Setting
two positions within that word selects the next scan state from all
27 incoming triples. The rest of the word can be the actual output
for any one of the four register values.
-/
namespace Rule30.Twin.Dual
open RingScan RingScan.Carry Loop

def output (q : Triple) (x : Tape) : Tape := fun i => (walks q x (i+1)).z.bit

theorem release (s : Pair) : walks (next s) emit 40=reset := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> decide

set_option maxHeartbeats 1600000 in
theorem emission (s : Pair) : ∀ i : Fin 40, output (next s) emit i.val=label s i.val := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

set_option maxHeartbeats 2400000 in
theorem reset_ports (u s : Pair) (q : Triple) : walks q (patch u s) 40=current s := by
  rcases q with ⟨x,y,z⟩
  rcases u with ⟨a,b⟩
  rcases s with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases x <;> cases y <;> cases z <;> decide

end Rule30.Twin.Dual
