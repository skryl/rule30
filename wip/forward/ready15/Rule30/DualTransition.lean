import Rule30.DualCore

/-!
Every map on a two-bit register fits in one byte. Bits at offset
2*(a+2b) and the next one give the two results for inputs a,b.
-/
namespace Rule30.Twin.Dual

abbrev Update := Pair → Pair

theorem Pair.small (s : Pair) : s.index<4 := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> decide

def encode (a b c d : Pair) : Code :=
  ⟨a.index+4*b.index+16*c.index+64*d.index,
    by have := a.small;have := b.small;have := c.small;have := d.small;omega⟩

def zero : Pair := ⟨false,false⟩
def low : Pair := ⟨true,false⟩
def high : Pair := ⟨false,true⟩
def both : Pair := ⟨true,true⟩

def compile (f : Update) := encode (f zero) (f low) (f high) (f both)

set_option maxHeartbeats 1200000 in
theorem all_inputs (a b c d : Pair) :
    let f := encode a b c d
    applyCode f zero=a ∧ applyCode f low=b ∧ applyCode f high=c ∧ applyCode f both=d := by
  rcases a with ⟨a,r⟩
  rcases b with ⟨b,s⟩
  rcases c with ⟨c,t⟩
  rcases d with ⟨d,u⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases r <;> cases s <;> cases t <;> cases u <;> decide

theorem action (f : Update) (s : Pair) : applyCode (compile f) s=f s := by
  obtain ⟨a,b,c,d⟩ := all_inputs (f zero) (f low) (f high) (f both)
  rcases s with ⟨x,y⟩
  cases x <;> cases y
  · exact a
  · exact c
  · exact b
  · exact d

end Rule30.Twin.Dual
