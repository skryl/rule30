import Rule30.ForwardLoomBraidScanSeries
import Rule30.PacketSpatial

/-! Finite programs allow blank exteriors. Infinite eventually periodic
programs admit a common periodic western tail independent of all three data
cells and the entire east. Its period may depend on the program. -/
namespace Rule30.ForwardLoom.Braid.Scan
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def Plan.finite (p : Plan) (a b c : Bool) (n : Nat) : Row := fun j =>
  if j< -24*↑n then false else p.seed a b c (fun _ => false) j

theorem Plan.blank (p : Plan) (a b c : Bool) (n : Nat) (j : Int)
    (h : j< -24*↑n ∨ 6<j) : p.finite a b c n j=false := by
  rcases h with l|l
  · exact if_pos l
  rw [Plan.finite,if_neg (by omega),Plan.seed,if_neg (by omega),if_neg (by omega)]

theorem Plan.finiteRun (p : Plan) (a b c : Bool) {k n : Nat} (h : k≤n) :
    Holds (atTurn (p.finite a b c n) k) (p.core a b c k).1 (p.core a b c k).2 (p.pin c k) := by
  intro i l
  rw [(p.runAll a b c (fun _ => false) k).2 i l]
  apply light_cone
  intro j a _
  unfold site at a
  rw [Plan.finite,if_neg (by omega)]

theorem Plan.finiteRead (p : Plan) (a b c : Bool) {k n : Nat} (h : k<n) (m : p.mode k=.scan) :
    run (p.finite a b c n) (15*k+11) (site k-1)=
      rule110 (p.core a b c k).1 (p.core a b c k).2 (p.pin c k) := by
  rw [←p.runScan a b c (fun _ => false) k m]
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

theorem Periodic.returned (h : Periodic p n s) (a b c : Bool) (e : Row) (j : Int)
    (l : j≤ -1-24*↑(n+s)) :
    right (p.seed a b c e) (15*(n+s)) j=right (p.seed a b c e) (15*n) (j+↑(24*s:Nat)) := by
  let z := j+24*↑(n+s)
  have u := (p.runAll a b c e (n+s)).1 z (by unfold z;omega)
  have v := (p.runAll a b c e n).1 z (by unfold z;omega)
  rw [atTurn,view,site,h.same] at u
  rw [atTurn,view,site] at v
  rw [right,right,show j+↑(15*(n+s):Nat)= -9*↑(n+s)+z by unfold z;omega,
    show j+↑(24*s:Nat)+↑(15*n:Nat)= -9*↑n+z by unfold z;omega]
  exact u.trans v.symm

theorem Periodic.west (h : Periodic p n s) :
    ∃u r : Nat,0<r ∧ u+r≤24*(n+s)+2^(30*(n+s)) ∧
      ∀a b c : Bool,∀e : Row,∀j : Int,j≤ -1-↑u → p.seed a b c e (j-r)=p.seed a b c e j := by
  have h0 := h.1
  have v := determines (d:=24*s) (by omega) (t:=15*(n+s)) (s:=15*n) (by omega)
    (h.returned false false false (fun _ => false))
  obtain ⟨g,r,l,u,w⟩ := v.repeats
  rw [show 2*(15*(n+s))=30*(n+s) by omega] at u
  refine ⟨24*(n+s)+g,r,l,by omega,?_⟩
  intro a b c e j k
  have z := w j (by omega)
  rw [Plan.seed,Plan.seed,if_pos (by omega),if_pos (by omega)] at z ⊢
  exact z

end Rule30.ForwardLoom.Braid.Scan
