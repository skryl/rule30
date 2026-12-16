import Rule30.ForwardLoomBraidRelaySeries
import Rule30.PacketSpatial

/-! Finite programs allow blank exteriors. Infinite eventually periodic
programs admit a common periodic western tail independent of both data
cells and the entire east. Its period may depend on the program. -/
namespace Rule30.ForwardLoom.Braid.Relay
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def Plan.finite (p : Plan) (d b : Bool) (n : Nat) : Row := fun j =>
  if j< -45*↑n then false else p.seed d b (fun _ => false) j

theorem Plan.blank (p : Plan) (d b : Bool) (n : Nat) (j : Int)
    (h : j< -45*↑n ∨ 14<j) : p.finite d b n j=false := by
  rcases h with l|l
  · exact if_pos l
  rw [Plan.finite,if_neg (by omega),Plan.seed,if_neg (by omega),if_neg (by omega)]

theorem Plan.finiteRun (p : Plan) (d b : Bool) {k n : Nat} (h : k≤n) :
    Holds (atTurn (p.finite d b n) k) (p.memory d b k) (p.pin b k) := by
  intro i l
  rw [(p.runAll d b (fun _ => false) k).2 i l]
  apply light_cone
  intro j a _
  unfold site at a
  rw [Plan.finite,if_neg (by omega)]

theorem Plan.finiteRead (p : Plan) (d b : Bool) {k n : Nat} (h : k<n) :
    run (p.finite d b n) (29*k+17) (site k+2)=p.memory d b (k+1) := by
  rw [←(p.observe d b (fun _ => false) k).2.2.2.1]
  apply light_cone
  intro j a _
  unfold site at a
  rw [Plan.finite,if_neg (by omega)]

def Periodic (p : Plan) (n s : Nat) := 0<s ∧
  ∀k,n≤k → p.mode (k+s)=p.mode k ∧ p.incoming (k+s)=p.incoming k

variable {p : Plan} {n s : Nat}

theorem Periodic.same (h : Periodic p n s) : p.deck (n+s)=p.deck n := by
  have a (m k : Nat) (l : n≤k) : p.build (k+s) m=p.build k m := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [Plan.build,Plan.build,show k+s+1=k+1+s by omega,ih _ (by omega),
        Plan.apply,Plan.apply,(h.2 k l).1,(h.2 k l).2]
  funext j
  rw [Plan.deck,Plan.deck,a _ n (by omega)]

theorem Periodic.returned (h : Periodic p n s) (d b : Bool) (e : Row) (j : Int)
    (l : j≤ -1-45*↑(n+s)) :
    right (p.seed d b e) (29*(n+s)) j=right (p.seed d b e) (29*n) (j+↑(45*s:Nat)) := by
  let z := j+45*↑(n+s)
  have u := (p.runAll d b e (n+s)).1 z (by unfold z;omega)
  have v := (p.runAll d b e n).1 z (by unfold z;omega)
  rw [atTurn,view,site,h.same] at u
  rw [atTurn,view,site] at v
  rw [right,right,show j+↑(29*(n+s):Nat)= -16*↑(n+s)+z by unfold z;omega,
    show j+↑(45*s:Nat)+↑(29*n:Nat)= -16*↑n+z by unfold z;omega]
  exact u.trans v.symm

theorem Periodic.west (h : Periodic p n s) :
    ∃a r : Nat,0<r ∧ a+r≤45*(n+s)+2^(58*(n+s)) ∧
      ∀d b : Bool,∀e : Row,∀j : Int,j≤ -1-↑a → p.seed d b e (j-r)=p.seed d b e j := by
  have h0 := h.1
  have v := determines (d:=45*s) (by omega) (t:=29*(n+s)) (s:=29*n) (by omega)
    (h.returned false false (fun _ => false))
  obtain ⟨a,r,l,u,w⟩ := v.repeats
  rw [show 2*(29*(n+s))=58*(n+s) by omega] at u
  refine ⟨45*(n+s)+a,r,l,by omega,?_⟩
  intro d b e j k
  have z := w j (by omega)
  rw [Plan.seed,Plan.seed,if_pos (by omega),if_pos (by omega)] at z ⊢
  exact z

end Rule30.ForwardLoom.Braid.Relay
