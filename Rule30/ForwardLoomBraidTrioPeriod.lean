import Rule30.ForwardLoomBraidTrioSeries
import Rule30.PacketSpatial

/-! Finite programs allow blank exteriors. Infinite eventually periodic
programs admit a common periodic western tail independent of all three data
cells and the entire east. Its period may depend on the program. -/
namespace Rule30.ForwardLoom.Braid.Trio
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def Plan.finite (p : Plan) (a b c : Bool) (n : Nat) : Row := fun j =>
  if j< -44*↑n then false else p.seed a b c (fun _ => false) j

theorem Plan.blank (p : Plan) (a b c : Bool) (n : Nat) (j : Int)
    (h : j< -44*↑n ∨ 10<j) : p.finite a b c n j=false := by
  rcases h with l|l
  · exact if_pos l
  rw [Plan.finite,if_neg (by omega),Plan.seed,if_neg (by omega),if_neg (by omega)]

theorem Plan.finiteRun (p : Plan) (a b c : Bool) {k n : Nat} (h : k≤n) :
    Holds (atTurn (p.finite a b c n) k) (p.memory a b c k) (p.middle b k) (p.pin c k) := by
  intro i l
  rw [(p.runAll a b c (fun _ => false) k).2 i l]
  apply light_cone
  intro j a _
  unfold site at a
  rw [Plan.finite,if_neg (by omega)]

theorem Plan.finiteRead (p : Plan) (a b c : Bool) {k n : Nat} (h : k<n) :
    run (p.finite a b c n) (27*k+15) (site k+1)=p.memory a b c (k+1) := by
  rw [←(p.observe a b c (fun _ => false) k).2.2.2.2.1]
  apply light_cone
  intro j a _
  unfold site at a
  rw [Plan.finite,if_neg (by omega)]

def Periodic (p : Plan) (n s : Nat) := 0<s ∧
  ∀k,n≤k → p.mode (k+s)=p.mode k ∧ p.side (k+s)=p.side k ∧ p.incoming (k+s)=p.incoming k

variable {p : Plan} {n s : Nat}

theorem Periodic.same (h : Periodic p n s) : p.deck (n+s)=p.deck n := by
  have a (m k : Nat) (l : n≤k) : p.build (k+s) m=p.build k m := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [Plan.build,Plan.build,show k+s+1=k+1+s by omega,ih _ (by omega),
        Plan.apply,Plan.apply,(h.2 k l).1,(h.2 k l).2.1,(h.2 k l).2.2]
  funext j
  rw [Plan.deck,Plan.deck,a _ n (by omega)]

theorem Periodic.returned (h : Periodic p n s) (a b c : Bool) (e : Row) (j : Int)
    (l : j≤ -1-44*↑(n+s)) :
    right (p.seed a b c e) (27*(n+s)) j=right (p.seed a b c e) (27*n) (j+↑(44*s:Nat)) := by
  let z := j+44*↑(n+s)
  have u := (p.runAll a b c e (n+s)).1 z (by unfold z;omega)
  have v := (p.runAll a b c e n).1 z (by unfold z;omega)
  rw [atTurn,view,site,h.same] at u
  rw [atTurn,view,site] at v
  rw [right,right,show j+↑(27*(n+s):Nat)= -17*↑(n+s)+z by unfold z;omega,
    show j+↑(44*s:Nat)+↑(27*n:Nat)= -17*↑n+z by unfold z;omega]
  exact u.trans v.symm

theorem Periodic.west (h : Periodic p n s) :
    ∃u r : Nat,0<r ∧ u+r≤44*(n+s)+2^(54*(n+s)) ∧
      ∀a b c : Bool,∀e : Row,∀j : Int,j≤ -1-↑u → p.seed a b c e (j-r)=p.seed a b c e j := by
  have h0 := h.1
  have v := determines (d:=44*s) (by omega) (t:=27*(n+s)) (s:=27*n) (by omega)
    (h.returned false false false (fun _ => false))
  obtain ⟨g,r,l,u,w⟩ := v.repeats
  rw [show 2*(27*(n+s))=54*(n+s) by omega] at u
  refine ⟨44*(n+s)+g,r,l,by omega,?_⟩
  intro a b c e j k
  have z := w j (by omega)
  rw [Plan.seed,Plan.seed,if_pos (by omega),if_pos (by omega)] at z ⊢
  exact z

end Rule30.ForwardLoom.Braid.Trio
