import Rule30.ForwardLoomBraidChannel
import Rule30.PacketSpatial

/-! For each eventually periodic mask stream all sixteen initial settings
share a periodic western exterior and a blank east. The western
period can depend on the stream. -/
namespace Rule30.ForwardLoom.Braid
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

theorem Repeats.returned (h : Repeats p n s) (b : State) (j : Int)
    (l : j≤ -1-14*↑(n+s)) :
    right (board p b) (8*(n+s)) j=right (board p b) (8*n) (j+↑(14*s:Nat)) := by
  let z := j+14*↑(n+s)
  have u := ((start p b).after (n+s)).base z (by unfold z;omega)
  have v := ((start p b).after n).base z (by unfold z;omega)
  rw [frame,view,origin,Nat.zero_add,h.same] at u
  rw [frame,view,origin,Nat.zero_add] at v
  rw [right,right,show j+↑(8*(n+s):Nat)= -6*↑(n+s)+z by unfold z;omega,
    show j+↑(14*s:Nat)+↑(8*n:Nat)= -6*↑n+z by unfold z;omega]
  exact u.trans v.symm

theorem Repeats.west (h : Repeats p n s) :
    ∃a d : Nat,0<d ∧ a+d≤14*(n+s)+2^(16*(n+s)) ∧
      ∀b : State,∀j : Int,j≤ -1-↑a → board p b (j-d)=board p b j := by
  have h0 := h.1
  have r := determines (d:=14*s) (by omega) (t:=8*(n+s)) (s:=8*n) (by omega)
    (h.returned (input false))
  obtain ⟨a,d,l,u,w⟩ := r.repeats
  rw [show 2*(8*(n+s))=16*(n+s) by omega] at u
  refine ⟨14*(n+s)+a,d,l,by omega,?_⟩
  intro b j e
  have z := w j (by omega)
  rw [board,board,if_pos (by omega),if_pos (by omega)] at z ⊢
  exact z

theorem east (p : Program) (b : State) (j : Int) (l : 9≤j) : board p b j=false := by
  rw [board,if_neg (by omega)]
  apply Nat.testBit_lt_two_pow
  have v : b.word<2^9 := by
    exact (by decide +kernel : ∀d x y z : Bool,(State.mk d x y z).word<2^9) _ _ _ _
  exact Nat.lt_of_lt_of_le v (Nat.pow_le_pow_right (by decide) (by omega))

end Rule30.ForwardLoom.Braid
