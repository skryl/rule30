import Rule30.PortWriteGateMemory

/-!
Sixteen left program cells suffice for the whole growing register
update. The left half-line supplies exactly those cells anew every
fourteen ticks.
-/
namespace Rule30.PortWrite
open Carrier
variable {x y : Row} {n : Nat}

theorem Same.eight (h : Same x y n) (a b : Bool) :
    Same ((Packed.card a b).setup x) ((Packed.card a b).setup y) (n+8) := by
  apply Same.earlier (n:=n+1) (k:=6)
  apply Same.farther
  intro j hj
  rw [Card.target,Card.target]
  split
  · rename_i e
    have u : (Packed.card a b).width=1 := rfl
    rw [show -(j:Int)+↑(Packed.card a b).width= -↑(j-1:Nat) by omega]
    exact h _ (by omega)
  rfl

namespace Gate

private def reference := first.setup (second.setup fun _ => false)

private theorem same : Same (tape program 0) reference 16 := by
  have q : Same (tape program 2) (fun _ => false) 0 := by intro j hj;omega
  have v : Same (tape program 1) (second.setup fun _ => false) 8 := by
    intro i hi
    have e := supply program 1 (-↑i) (by omega)
    exact e.trans (q.eight true false i hi)
  intro i hi
  have e := supply program 0 (-↑i) (by omega)
  exact e.trans (v.eight false true i hi)

def mask : Nat := 0xaa5d

set_option maxRecDepth 4000 in
private theorem computed (k : Fin 16) :
    reference (↑k.val-15)=mask.testBit k.val := by
  decide +revert +kernel

theorem raw (i : Nat) (hi : i<16) : tape program 0 (↑i-15)=mask.testBit i := by
  have a := same (15-i) (by omega)
  rw [show -(↑(15-i:Nat):Int)=↑i-15 by omega] at a
  exact a.trans (computed ⟨i,hi⟩)

end Gate
end Rule30.PortWrite
