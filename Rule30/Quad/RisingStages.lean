import Rule30.Quad.RisingDirect

/-!
A physical sequence of two-site contacts on one autonomous orbit.
Each second address becomes the next first address. The controllers
at the large addresses are translated finite windows.
-/
namespace Rule30.Quad.Rising
open Parity (seed date)
open Parity.Choice.Link (Chain Contact Linked joint)

def Loaded (a r : Nat) := 8≤r ∧ Bounded (seed a) r
def depth (r n : Nat) := r+(2*n+2)*272+514
def offset (r n : Nat) := delay (depth r n)
def factor : Nat := 2^544-1

set_option exponentiation.threshold 1024
variable {a r n : Nat}

theorem loads (a : Nat) : Loaded a (a+8) := by
  refine ⟨by omega,?_⟩
  intro j hj
  rw [show j=2+↑(j-2).toNat by omega,←Parity.word]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (show a≤(j-2).toNat by omega)))

theorem extend (r n : Nat) : offset r (n+1)=target (depth r n) factor := by
  rw [offset,delay,show depth r (n+1)=depth r n+544 by unfold depth;omega,Nat.pow_add,
      target,delay,factor]
  have one : 1≤2^544 := Nat.two_pow_pos _
  rw [←show 1+(2^544-1)=2^544 by omega]
  simp only [Nat.add_sub_cancel_left,Nat.mul_add,Nat.mul_one]

theorem ahead (r n : Nat) : r+(2*n+2)*272<offset r n := by
  have q : depth r n<offset r n := Nat.lt_two_pow_self
  unfold depth at q
  omega

theorem increasing (r n : Nat) : offset r n<offset r (n+1) := by
  rw [extend,offset,target]
  have f : 0<factor := by unfold factor;decide
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos _) f)

def Stage (a r n : Nat) :=
  ∃ i k d : Nat, ∃ b : Bool, (i=2*n+1 ∨ i=2*n+2) ∧ 1≤k ∧ k≤2 ∧
    (d=7 ∨ d=11) ∧
    let t := date i-(k+d)
    let x := run (seed a) t
    Chain x k d b ∧
    IsTest x (depth r n) factor k d b

theorem stage (h : Loaded a r) (n : Nat) : Stage a r n := by
  obtain ⟨i,idx,_,p⟩ := joint a (2*n)
  have one {k d : Nat} {b : Bool} (c : Contact (seed a) (date i) k d b)
      (pos : 1≤k) (sm : k≤2) (len : d=7 ∨ d=11) : Stage a r n := by
    refine ⟨i,k,d,b,idx,pos,sm,len,c.2,?_⟩
    have r8 := h.1
    apply direct c.2 (h.2.after _) (by omega) _ (by omega)
    unfold depth date
    omega
  rcases p with q|q|q
  · exact one q (by decide) (by decide) (by decide)
  · exact one q (by decide) (by decide) (by decide)
  exact one q (by decide) (by decide) (by decide)

end Rule30.Quad.Rising
