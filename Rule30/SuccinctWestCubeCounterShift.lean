import Rule30.SuccinctWestCubeCounterSixRun

/-! Two classes of operations at the upper pair. Low q gives an XOR
mask. High q gives a rotation by one, with the direction chosen by
the lower four bits. One sign pin copied three times selects between
controlled increment and controlled decrement. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six
set_option Elab.async false
set_option maxHeartbeats 8500000
attribute [local irreducible] Rule30.run

def reverse (a : Fin 16) :=
  decide (a.val=0 ∨ a.val=1 ∨ a.val=6 ∨ a.val=8 ∨ a.val=11 ∨ a.val=12)

theorem masks : ∀a b,(upper false a b).val=(b.val ^^^ (upper false a 0).val) := by
  decide +kernel

theorem signed : ∀a b,upper true a b=add b (if reverse a then 3 else 1) := by
  decide +kernel

def select (up : Bool) : Fin 16 := if up then 15 else 1
def amount (up q : Bool) : Nat := if q then (if up then 1 else 3) else 0

theorem selected : ∀up q b,upper q (select up) b=add b (amount up q) := by
  decide +kernel

theorem pins : ∀up b,∀i : Fin 6,
    (pack (select up) b).val.testBit i.val=
      (if i.val=0 then true else if i.val<4 then up else b.val.testBit (i.val-4)) := by
  decide +kernel

def Register (x : Row) (o : Int) (up q : Bool) (b : Fin 4) := Holds x o q (pack (select up) b)

variable {x : Row} {o : Int} {up q : Bool} {b : Fin 4}

theorem step (h : Register x o up q b) :
    Register (run x 548864) (o+548864) up q (add b (amount up q)) := by
  have a := update h
  rw [selected] at a
  exact a

theorem motion (h : Register x o up q b) (n : Nat) :
    Register (run x (548864*n)) (o+↑(548864*n:Nat)) up q (add b (amount up q*n)) := by
  induction n with
  | zero =>
    have z : add b 0=b := Fin.ext (by unfold add;simp;omega)
    rw [Nat.mul_zero,Nat.mul_zero,z,Rule30.run,Int.natCast_zero,Int.add_zero]
    exact h
  | succ n ih =>
    have z := step ih
    rw [←run_add,add_twice,show 548864*n+548864=548864*(n+1) by omega,
      show o+↑(548864*n:Nat)+548864=o+↑(548864*(n+1):Nat) by omega,
      ←Nat.mul_succ] at z
    exact z

theorem digits (h : Register x o up q b) :
    x (o-1)=true ∧ x (o-2)=up ∧ x (o-3)=up ∧ x (o-4)=up ∧
    x (o-5)=b.val.testBit 0 ∧ x (o-6)=b.val.testBit 1 := by
  have a (i : Fin 6) := (h.1 _ i.isLt).trans (pins up b i)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [show o-1=o-1-↑(0:Nat) by omega]
    exact a ⟨0,by decide⟩
  · rw [show o-2=o-1-↑(1:Nat) by omega]
    exact a ⟨1,by decide⟩
  · rw [show o-3=o-1-↑(2:Nat) by omega]
    exact a ⟨2,by decide⟩
  · rw [show o-4=o-1-↑(3:Nat) by omega]
    exact a ⟨3,by decide⟩
  · rw [show o-5=o-1-↑(4:Nat) by omega]
    exact a ⟨4,by decide⟩
  · rw [show o-6=o-1-↑(5:Nat) by omega]
    exact a ⟨5,by decide⟩

end Rule30.Succinct.West.Wave.Cube.Counter.Six
