import Rule30.ForwardLoomBraidChain110Series
import Rule30.PacketSpatial

/-! Finite programs allow blank exteriors. Infinite eventually periodic
programs admit a common periodic western tail independent of the input
cell and the entire east. Its period may depend on the program. -/
namespace Rule30.ForwardLoom.Braid.Chain110
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def Plan.finite (p : Plan) (a : Bool) (n : Nat) : Row := fun j =>
  if j< -43*↑n then false else p.seed a (fun _ => false) j

theorem Plan.blank (p : Plan) (a : Bool) (n : Nat) (j : Int)
    (h : j< -43*↑n ∨ 11<j) : p.finite a n j=false := by
  rcases h with l|l
  · exact if_pos l
  rw [Plan.finite,if_neg (by omega),Plan.seed,if_neg (by omega),if_neg (by omega)]

theorem Plan.finiteRun (p : Plan) (a : Bool) {k n : Nat} (h : k≤n) :
    Holds (atTurn (p.finite a n) k) (p.value a 0 k) := by
  intro i l
  rw [(p.runAll a (fun _ => false) k).2 i l]
  apply light_cone
  intro j a _
  unfold site at a
  rw [Plan.finite,if_neg (by omega)]

theorem Plan.finiteRead (p : Plan) (a : Bool) {k n : Nat} (h : k<n) :
    run (p.finite a n) (26*k+26) (site k-6)=p.value a 0 (k+1) := by
  rw [←(p.observe a (fun _ => false) k).2.2.2]
  apply light_cone
  intro j l _
  unfold site at l
  rw [Plan.finite,if_neg (by omega)]

def Periodic (p : Plan) (n s : Nat) := 0<s ∧
  ∀k,n≤k → p.b (k+s)=p.b k ∧ p.c (k+s)=p.c k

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

theorem Periodic.returned (h : Periodic p n s) (a : Bool) (e : Row) (j : Int)
    (l : j≤ -1-43*↑(n+s)) :
    right (p.seed a e) (26*(n+s)) j=right (p.seed a e) (26*n) (j+↑(43*s:Nat)) := by
  let z := j+43*↑(n+s)
  have u := (p.runAll a e (n+s)).1 z (by unfold z;omega)
  have v := (p.runAll a e n).1 z (by unfold z;omega)
  rw [atTurn,view,site,h.same] at u
  rw [atTurn,view,site] at v
  rw [right,right,show j+↑(26*(n+s):Nat)= -17*↑(n+s)+z by unfold z;omega,
    show j+↑(43*s:Nat)+↑(26*n:Nat)= -17*↑n+z by unfold z;omega]
  exact u.trans v.symm

theorem Periodic.west (h : Periodic p n s) :
    ∃m r : Nat,0<r ∧ m+r≤43*(n+s)+2^(52*(n+s)) ∧
      ∀a : Bool,∀e : Row,∀j : Int,j≤ -1-↑m → p.seed a e (j-r)=p.seed a e j := by
  have h0 := h.1
  have v := determines (d:=43*s) (by omega) (t:=26*(n+s)) (s:=26*n) (by omega)
    (h.returned false (fun _ => false))
  obtain ⟨a,r,l,u,w⟩ := v.repeats
  rw [show 2*(26*(n+s))=52*(n+s) by omega] at u
  refine ⟨43*(n+s)+a,r,l,by omega,?_⟩
  intro a e j k
  have z := w j (by omega)
  rw [Plan.seed,Plan.seed,if_pos (by omega),if_pos (by omega)] at z ⊢
  exact z

end Rule30.ForwardLoom.Braid.Chain110
