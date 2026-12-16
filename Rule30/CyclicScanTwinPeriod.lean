import Rule30.CyclicScanTwinStream

/-! A common periodic western tail for eventually periodic controls.
Any finite number of simultaneous writes also fits two blank exteriors. -/
namespace Rule30.CyclicScan.Twin
open ForwardLoom.Braid
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Trio (Holds stored)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
set_option Elab.async false

variable {p : Code} {n s : Nat}

def Periodic (p : Code) (n s : Nat) := 0<s ∧ ∀k, n≤k → p (k+s)=p k

theorem Periodic.same (h : Periodic p n s) : stock p (n+s)=stock p n := by
  have eq (d k : Nat) (l : n≤k) (y : Row) : stack p (k+s) y d=stack p k y d := by
    induction d generalizing k with
    | zero => rfl
    | succ d ih =>
      rw [stack,stack,show k+s+1=k+1+s by omega,ih _ (by omega),h.2 _ l]
  funext i
  rw [stock,stock,eq _ n (by omega)]

theorem Periodic.returned (h : Periodic p n s) (z : Bits) (e : Row)
    (j : Int) (l : j≤ -1-232*↑(n+s)) :
    right (seed p z e) (157*(n+s)) j=right (seed p z e) (157*n) (j+↑(232*s:Nat)) := by
  let i := j+232*↑(n+s)
  have u := (all p z e (n+s)).1 i (by unfold i;omega)
  have v := (all p z e n).1 i (by unfold i;omega)
  rw [atRound,after,view,site,h.same] at u
  rw [atRound,after,view,site] at v
  rw [right,right,show j+↑(157*(n+s):Nat)= -75*↑(n+s)+i by unfold i;omega,
    show j+↑(232*s:Nat)+↑(157*n:Nat)= -75*↑n+i by unfold i;omega]
  exact u.trans v.symm

theorem Periodic.west (h : Periodic p n s) :
    ∃u r : Nat,0<r ∧ u+r≤232*(n+s)+2^(314*(n+s)) ∧
      ∀z : Bits,∀e : Row,∀j : Int,j≤ -1-↑u → seed p z e (j-r)=seed p z e j := by
  have h0 := h.1
  have v := determines (d:=232*s) (by omega) (t:=157*(n+s)) (s:=157*n) (by omega)
    (h.returned (false,false) (fun _ => false))
  obtain ⟨g,r,l,u,w⟩ := v.repeats
  rw [show 2*(157*(n+s))=314*(n+s) by omega] at u
  refine ⟨232*(n+s)+g,r,l,by omega,?_⟩
  intro z e j k
  have t := w j (by omega)
  simpa only [seed,attach,if_pos (show j-(r:Int)<0 by omega),if_pos (show j<0 by omega)] using t

def finite (p : Code) (z : Bits) (n : Nat) : Row := fun i =>
  if i< -budget n then false else seed p z (fun _ => false) i

theorem outside (p : Code) (z : Bits) (n : Nat) (i : Int) (l : i< -232*↑n ∨ 10<i) :
    finite p z n i=false := by
  unfold finite budget
  split
  · rfl
  rw [seed,attach,if_neg (by omega),if_neg (by omega)]

theorem limited (p : Code) (z : Bits) {n k : Nat} (l : k≤n) :
    Holds (atRound (finite p z n) k) (eval p 0 z k).1 (eval p 0 z k).2 true := by
  intro i u
  rw [(all p z (fun _ => false) k).2 i u]
  apply light_cone
  intro j lo _
  unfold site at lo
  rw [finite,if_neg (by unfold budget;omega)]

end Rule30.CyclicScan.Twin
