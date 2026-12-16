import Rule30.ForwardLoomBraidDuplexRows
import Rule30.PacketSpatial

/-! Eventually periodic raw inputs admit an eventually periodic
western tail independent of all cells east of the initial word. -/
namespace Rule30.ForwardLoom.Braid.Duplex
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def Periodic (p : Plan) (n s : Nat) := 0<s ∧
  ∀k,n≤k → p (k+s)=p k

variable {p : Plan} {n s : Nat}

theorem Periodic.same (h : Periodic p n s) : p.deck (n+s)=p.deck n := by
  have a (m k : Nat) (l : n≤k) : p.build (k+s) m=p.build k m := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [Plan.build,Plan.build,show k+s+1=k+1+s by omega,ih _ (by omega),
        Plan.apply,Plan.apply,show k+s+1=k+1+s by omega,h.2 (k+1) (by omega)]
  funext j
  rw [Plan.deck,Plan.deck,a _ n (by omega)]

theorem Periodic.returned (h : Periodic p n s) (e : Row) (j : Int)
    (l : j≤ -1-21*↑(n+s)) :
    right (board p e) (12*(n+s)) j=right (board p e) (12*n) (j+↑(21*s:Nat)) := by
  let z := j+21*↑(n+s)
  have u := (runAll p e (n+s)).1 z (by unfold z;omega)
  have v := (runAll p e n).1 z (by unfold z;omega)
  rw [atTurn,view,site,h.same] at u
  rw [atTurn,view,site] at v
  rw [right,right,show j+↑(12*(n+s):Nat)= -9*↑(n+s)+z by unfold z;omega,
    show j+↑(21*s:Nat)+↑(12*n:Nat)= -9*↑n+z by unfold z;omega]
  exact u.trans v.symm

theorem Periodic.west (h : Periodic p n s) :
    ∃u r : Nat,0<r ∧ u+r≤21*(n+s)+2^(24*(n+s)) ∧
      ∀e : Row,∀j : Int,j≤ -1-↑u → board p e (j-r)=board p e j := by
  have h0 := h.1
  have v := determines (d:=21*s) (by omega) (t:=12*(n+s)) (s:=12*n) (by omega)
    (h.returned (fun _ => false))
  obtain ⟨g,r,l,u,w⟩ := v.repeats
  rw [show 2*(12*(n+s))=24*(n+s) by omega] at u
  refine ⟨21*(n+s)+g,r,l,by omega,?_⟩
  intro e j k
  have z := w j (by omega)
  rw [board,board,if_pos (by omega),if_pos (by omega)] at z ⊢
  exact z

end Rule30.ForwardLoom.Braid.Duplex
