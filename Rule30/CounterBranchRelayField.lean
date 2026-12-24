import Rule30.CounterBranchRelayBits
import Rule30.CounterBranchWrite

/-! The time strip starts at ray -134. The western half-line has spatial period 498 and returns in six moving ticks. Positive input offsets are independent of the downstream addresses. -/
namespace Rule30.CounterBranch.Relay
open Carrier (Agree ray)
open Transit.Wake
open WriteChain.Bank.ForkCheck (pulse mask)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def west (j : Int) :=
  (0x4c545548d409f870c46ec8fca10c1382536e6403a01015355105261c84be5dd10e694bf9c98c1b3e49c494954154c8c5fbc8ade162273cd1da117d20c3e6 : Nat).testBit
    ((j+134)%498).toNat

def row (v : Nat) : Row := fun j => if j< -134 then west j else v.testBit (j+134).toNat
def input (q r s : Bool) := row (word q r s)

theorem periodic (t : Nat) (i j : Int) (e : i%498=j%498) : ray west t i=ray west t j := by
  induction t generalizing i j with
  | zero => rw [start,start,west,west,show (i+134)%498=(j+134)%498 by omega]
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance]
    congr 1 <;> apply ih <;> omega

set_option maxHeartbeats 12000000 in
theorem cycle : ray west 6=west := by
  have table (i : Fin 498) : ray west 6 i.val=west i.val := by decide +revert +kernel
  funext j
  let i : Fin 498 := ⟨(j%498).toNat,by omega⟩
  have e : j%498=i.val%498 := by change j%498=(↑(j%498).toNat:Int)%498;omega
  rw [periodic 6 j _ e,table,west,west,show ((i.val:Int)+134)%498=(j+134)%498 by omega]

theorem phase (w t : Nat) : Agree (-135) (ray (row w) t) (ray west (t%6)) := by
  have h : Agree (-135) (row w) west := fun j l => if_pos (by omega)
  have f : Closed west 6 (-135) := fun j _ => by rw [cycle]
  intro i l
  have a := (f.multiple (t/6)).repeat (t%6) _ l
  rw [Nat.mod_add_div] at a
  exact (h.after t _ l).trans a

theorem edge (w t i : Nat) (l : i<2) :
    ray (row w) t (↑i-136)=(drive t).testBit i := by
  have c : ∀p : Fin 6,∀k : Fin 2,
      ray west p.val (↑k.val-136)=(drive p.val).testBit k.val := by decide +kernel
  rw [phase w t _ (by omega),show drive t=drive (t%6) by simp [drive]]
  exact c ⟨_,by omega⟩ ⟨i,l⟩

theorem pins (q r s : Bool) :
    input q r s (-1)=q ∧ input q r s 0=r ∧ input q r s 5=s := by
  decide +revert +kernel

theorem fixed (q r s a b c : Bool) (j : Int) (h : j≠ -1) (k : j≠0) (v : j≠5) :
    input q r s j=input a b c j := by
  have table : ∀q r s : Bool,∀i : Fin 142,i.val≠133 → i.val≠134 → i.val≠139 →
      (word q r s).testBit i.val=(word false false false).testBit i.val := by decide +kernel
  have bound : ∀q r s : Bool,word q r s<2^142 := by decide +kernel
  rw [input,input,row,row]
  split
  · rfl
  by_cases g : (j+134).toNat<142
  · let i : Fin 142 := ⟨_,g⟩
    have u (x y z : Bool) := table x y z i (by unfold i;omega)
      (by unfold i;omega) (by unfold i;omega)
    exact (u q r s).trans (u a b c).symm
  have u (x y z : Bool) := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bound x y z)
    (Nat.pow_le_pow_right (by decide) (show 142≤(j+134).toNat by omega)))
  rw [u,u]

theorem first (q r s : Bool) : ray (input q r s) 2 1=(q && r) := by
  decide +revert +kernel

end Rule30.CounterBranch.Relay
