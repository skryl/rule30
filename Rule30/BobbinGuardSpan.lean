import Rule30.BobbinGuardRatio

/-! Every phase and every sufficiently short tape is accepted
during the very same physical wait, with no compilation. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line)
open Queue.Binary (body age capacity)
open Queue.Fast (raw)
open Fifo (phase Digit)
open Fifo.Lace (Pairs same)
open Fifo.Lace.Return (input board)
set_option Elab.async false
set_option maxRecDepth 12000

variable {j q d A : Nat} {v x : Word} {u : Pairs}

theorem seek (z : age q v≤A) (h : A<age (q+5*d) v) :
    ∃ k,q≤k ∧ k%5=q%5 ∧ A<age k v ∧ age k v≤32*A := by
  induction d with
  | zero => exact (Nat.not_lt_of_ge z h).elim
  | succ d ih =>
    by_cases l : A<age (q+5*d) v
    · exact ih l
    refine ⟨q+5*(d+1),by omega,by omega,h,?_⟩
    have e : age (q+5*(d+1)) v=32*age (q+5*d) v := by
      rw [age,age,Nat.mul_succ 5 d,←Nat.add_assoc,Nat.pow_add 2 (q+5*d),
        show (2^5:Nat)=32 from rfl,Nat.mul_comm _ 32,Nat.mul_assoc]
    rw [e]
    omega

theorem existsRank (z : age q v≤A) :
    ∃ k,q≤k ∧ k%5=q%5 ∧ A<age k v ∧ age k v≤32*A := by
  apply seek (d:=A) z
  have u : q+5*A<2^(q+5*A) := Nat.lt_two_pow_self
  have f : 2^(q+5*A)≤age (q+5*A) v := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem firstGrid (v x : Word) (j : Nat) (a : Digit) (l : v.length+6≤x.length) :
    ∃ k,j≤k ∧ phase k=a ∧ age j x<age k v ∧ age k v≤32*age j x := by
  let r := j+(a.val+5-j%5)%5
  have p : r%5=a.val := by unfold r;omega
  have e := (bracket r v).2
  have b := (bracket j x).1
  have f := Nat.pow_le_pow_right (by decide : 0<2)
    (show r+v.length+3≤j+x.length+1 by unfold r;omega)
  rw [Nat.pow_add 2 (r+v.length),show (2^3:Nat)=8 from rfl] at f
  obtain ⟨k,u,g,h,z⟩ := existsRank (by omega : age r v≤age j x)
  exact ⟨k,by unfold r at u;omega,Fin.ext (g.trans p),h,z⟩

theorem span (g : ¬same u) (z : Window u j) (l : v.length+6≤Width u j) (a : Digit) :
    ∃ k n,phase k=a ∧ Insert (clock u) source (input u) j k n v := by
  obtain ⟨k,b,p,h,f⟩ := firstGrid v _ j a l
  have y := ratio z (by omega)
  have e := (board u).initialAge (input u)
  obtain ⟨_,c,d⟩ := Queue.Binary.reaches e (lives g j)
  have s := (Queue.Binary.reaches e (lives g (j+1))).2.1
  change (clock u).E+_=age j (line source (input u) j) at c
  change (clock u).E+_=age (j+1) (line source (input u) (j+1)) at s
  refine ⟨k,age k v-(clock u).E,p,by omega,by omega,by omega,?_⟩
  have r : v.length≤Width u j := by omega
  exact Nat.le_trans r (Nat.le_trans d
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _))

theorem simultaneous (g : ¬same u) (N : Nat) :
    ∃ j,N<j ∧ Window u j ∧
      ∀ (v : Word),v.length≤N → ∀ a : Digit,∃ k n,
        phase k=a ∧ Insert (clock u) source (input u) j k n v := by
  obtain ⟨j,e,r,h⟩ := growth g (N+6)
  exact ⟨j,by omega,h,fun _ l => span g h (by omega)⟩

end Rule30.ForwardLoom.Bobbin.Guard
