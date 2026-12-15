import Rule30.ForwardLoomOctetEdit
import Rule30.PacketSpatial

/-! For each eventually periodic mask stream both initial settings
share a periodic western exterior and a blank east. The western
period can depend on the stream. -/
namespace Rule30.ForwardLoom.Octet
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def Repeats (p : Program) (n s : Nat) := 0<s ∧ ∀k,n≤k → p (k+s)=p k

variable {p : Program} {n s : Nat}

theorem Repeats.same (h : Repeats p n s) : deck p (n+s)=deck p n := by
  have a (m k : Nat) (l : n≤k) : build p (k+s) m=build p k m := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [build,build,h.2 k l,show k+s+1=k+1+s by omega,ih _ (by omega)]
  funext j
  rw [deck,deck,a _ n (by omega)]

theorem Repeats.returned (h : Repeats p n s) (b : Bool) (j : Int)
    (l : j≤ -1-18*↑(n+s)) :
    right (board p b) (10*(n+s)) j=right (board p b) (10*n) (j+↑(18*s:Nat)) := by
  let z := j+18*↑(n+s)
  have u := ((start p b).after (n+s)).base z (by unfold z;omega)
  have v := ((start p b).after n).base z (by unfold z;omega)
  rw [frame,view,origin,Nat.zero_add,h.same] at u
  rw [frame,view,origin,Nat.zero_add] at v
  rw [right,right,show j+↑(10*(n+s):Nat)= -8*↑(n+s)+z by unfold z;omega,
    show j+↑(18*s:Nat)+↑(10*n:Nat)= -8*↑n+z by unfold z;omega]
  exact u.trans v.symm

theorem Repeats.west (h : Repeats p n s) :
    ∃a d : Nat,0<d ∧ a+d≤18*(n+s)+2^(20*(n+s)) ∧
      ∀b (j : Int),j≤ -1-↑a → board p b (j-d)=board p b j := by
  have h0 := h.1
  have r := determines (d:=18*s) (by omega) (t:=10*(n+s)) (s:=10*n) (by omega)
    (h.returned false)
  obtain ⟨a,d,l,u,w⟩ := r.repeats
  rw [show 2*(10*(n+s))=20*(n+s) by omega] at u
  refine ⟨18*(n+s)+a,d,l,by omega,?_⟩
  intro b j e
  have z := w j (by omega)
  rw [board,board,if_pos (by omega),if_pos (by omega)] at z ⊢
  exact z

theorem east (p : Program) (b : Bool) (j : Int) (l : 50≤j) : board p b j=false := by
  rw [board,if_neg (by omega)]
  apply Nat.testBit_lt_two_pow
  have v : packet empty b<2^50 := by cases b <;> decide +kernel
  exact Nat.lt_of_lt_of_le v (Nat.pow_le_pow_right (by decide) (by omega))

theorem onlySwitch (p : Program) (j : Int) :
    board p false j≠board p true j ↔ j=0 := by
  by_cases h : j=0
  · subst j
    rw [board,board,if_neg (by decide),if_neg (by decide),Int.toNat_zero,
      (direct _ _).1,(direct _ _).1]
    decide
  rw [board,board]
  split
  · simp [h]
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (show j.toNat≠0 by omega)
  rw [e,tail,tail]
  simp [h]

end Rule30.ForwardLoom.Octet
