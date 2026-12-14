import Rule30.TransitWestMail

/-!
An explicit 32-cell receiver. Put one of 10,01 arbitrarily far away
at an aligned distance. A moving signal gives the exact first arrival
and the output 16 ticks later is the complement of the payload.
-/
namespace Rule30.Transit.West.Wait.Nand
open Ruler (frame)

def program : List Gates.Instruction := [(true,7)]
def bits : Nat := 0x80006430

private def patch (i : Nat) : Bool :=
  if i<18 then (Commands.emit (Gates.tape 0 program) 0 18)[17-i]?.getD false
  else decide (i=31)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
private theorem table (i : Fin 32) : bits.testBit i.val=patch i.val := by
  decide +revert +kernel

theorem packed (n : Nat) : Packet.Has (base program 16) (-17) n bits := by
  intro i _
  by_cases lo : i<32
  · have q : bits.testBit i=patch i := table ⟨i,lo⟩
    rw [q,patch,base]
    by_cases first : i<18
    · rw [if_pos first,if_neg (by omega),if_pos ⟨by omega,by omega⟩,Gates.station,
        if_pos (by omega),Commands.emit_eq,List.getElem?_eq_getElem (by simp;omega),
        List.getElem_ofFn]
      simp [show -(↑(17-i):Int) = -17+i by omega]
    rw [if_neg first]
    by_cases e : i=31
    · rw [e,if_pos (by decide)];rfl
    rw [if_neg (by omega),if_pos ⟨by omega,by omega⟩,Gates.station,if_neg (by omega)]
    simp [e]
  have le : bits<2^i := Nat.lt_of_lt_of_le (show bits<2^32 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow le,base.blank _ _ _ (by omega)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem cycle : Packet.evolve bits 2048=bits := by decide +kernel

theorem periodic (j : Int) (lo : -17≤j) : frame (base program 16) 2048 j=base program 16 j := by
  let i := (j+17).toNat
  let n := i+1
  have q := (packed (n+2*2048)).after 2048 (m:=n) (Nat.le_refl _) i (by unfold n;omega)
  rw [cycle,packed n i (by unfold n;omega),
    show (-17:Int)+↑(2048:Nat)+i=j+↑(2048:Nat) by unfold i;omega,
    show (-17:Int)+i=j by unfold i;omega] at q
  exact q.symm

theorem armed (k : Nat) : Armed program 16 (2048*k) := by
  have e (j : Int) (lo : -17≤j) : frame (base program 16) (2048*k) j=base program 16 j := by
    induction k with
    | zero => rw [Nat.mul_zero,Ruler.origin]
    | succ k ih =>
      rw [Nat.mul_succ,Nat.add_comm,Ruler.add,Ruler.same periodic _ j lo,ih]
  intro j lo hi
  rw [e j (by omega),base.installed _ _ _ lo hi]

theorem wait (k : Nat) (b : Bool) (tail : Row) :
    let n := 2048*(k+1)
    let x := send program 16 n b tail
    (∀ t, t<n → frame x t 14=true) ∧ frame x n 14=false ∧ frame x n 15=b ∧
      frame x (n+16) (-17)= !b := by
  obtain ⟨m,h⟩ := send.ok program 16 (show 2≤2048*(k+1) by omega) b tail
  have q := m.answer h (armed (k+1)) (by decide)
  have v (u : Bool) : Gates.result program u= !u := by decide +revert +kernel
  rw [v] at q
  exact ⟨m.before,m.arrival.1,m.arrival.2,q⟩

end Rule30.Transit.West.Wait.Nand
