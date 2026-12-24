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
set_option exponentiation.threshold 1024

def leftWord : Nat :=
  0x4c545548d409f870c46ec8fca10c1382536e6403a01015355105261c84be5dd10e694bf9c98c1b3e49c494954154c8c5fbc8ade162273cd1da117d20c3e6

def west (j : Int) := leftWord.testBit ((j+134)%498).toNat

def row (v : Nat) : Row := fun j => if j< -134 then west j else v.testBit (j+134).toNat
def input (q r s : Bool) := row (word q r s)

def rot (w i : Nat) := ((w <<< i) ||| (w >>> (498-i))) &&& mask 498

def band : Nat → Nat
  | 0 => leftWord
  | n+1 => let w := band n; rot w 2 ^^^ (rot w 1 ||| w)

theorem turnBit (w k i : Nat) (a : w<2^498) (b : k≤498) (d : i<498) :
    (rot w k).testBit i=w.testBit ((i+498-k)%498) := by
  have f : (mask 498).testBit i=true := by
    rw [mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true d]
  rw [rot,Nat.testBit_and,f,Bool.and_true,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases l : k≤i
  · have e := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a
      (Nat.pow_le_pow_right (by decide) (show 498≤498-k+i by omega)))
    rw [decide_eq_true l,Bool.true_and,e,Bool.or_false,show (i+498-k)%498=i-k by omega]
  rw [decide_eq_false l,Bool.false_and,Bool.false_or,show (i+498-k)%498=498-k+i by omega]

theorem advanceBand (t i : Nat) (l : t<6) (h : i<498) :
    (band (t+1)).testBit i =
    localRule ((band t).testBit ((i+498-2)%498))
      ((band t).testBit ((i+498-1)%498)) ((band t).testBit i) := by
  have small : ∀j : Fin 6,band j.val<2^498 := by decide +kernel
  have g : band t<2^498 := small ⟨_,l⟩
  simp only [band,Nat.testBit_xor,Nat.testBit_or,turnBit _ 2 _ g (by decide) h,
    turnBit _ 1 _ g (by decide) h,localRule]

theorem physicalBand (t : Nat) (l : t≤6) (j : Int) :
    ray west t j=(band t).testBit ((j+134)%498).toNat := by
  induction t generalizing j with
  | zero => rw [start];rfl
  | succ t ih =>
    rw [Carrier.advance,ih (by omega),ih (by omega),ih (by omega),
      advanceBand _ _ (by omega) (by omega),
      show ((j-2+134)%498).toNat=(((j+134)%498).toNat+498-2)%498 by omega,
      show ((j-1+134)%498).toNat=(((j+134)%498).toNat+498-1)%498 by omega]

theorem cycle : ray west 6=west := by
  funext j
  rw [physicalBand _ (by decide),show band 6=leftWord by decide +kernel]
  rfl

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
    have u (x y z : Bool) := table x y z i (by dsimp [i];omega)
      (by dsimp [i];omega) (by dsimp [i];omega)
    exact (u q r s).trans (u a b c).symm
  have u (x y z : Bool) := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bound x y z)
    (Nat.pow_le_pow_right (by decide) (show 142≤(j+134).toNat by omega)))
  rw [u,u]

theorem first (q r s : Bool) : ray (input q r s) 2 1=(q && r) := by
  decide +revert +kernel

end Rule30.CounterBranch.Relay
