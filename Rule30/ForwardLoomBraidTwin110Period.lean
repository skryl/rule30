import Rule30.ForwardLoomBraidTwin110Program
import Rule30.PacketSpatial

/-! Finite programs admit free exteriors and eventually periodic
programs admit a periodic western tail shared by all input pairs.
The tail period can depend on the program. -/
namespace Rule30.ForwardLoom.Braid.Twin110.Program
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

theorem increase (p : Program) (n k : Nat) :
    p.width 0 n+24*k≤p.width 0 (n+k) ∧ p.ticks 0 n+16*k≤p.ticks 0 (n+k) ∧
    p.width 0 (n+k)+2*p.ticks 0 n≤p.width 0 n+2*p.ticks 0 (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc,width,ticks]
    cases p.cmd (0+(n+k)) <;> simp only [Cmd.width,Cmd.ticks] <;> omega

theorem finite (p : Program) (s : Data) (e x : Row) {k n : Nat} (h : k≤n)
    (patch : ∀j,-↑(p.width 0 n)≤j → x j=p.seed s e j) :
    Holds (p.atTurn x 0 k) (p.value s 0 k) := by
  have r := (p.increase k (n-k)).1
  rw [Nat.add_sub_of_le h] at r
  intro i l
  rw [(p.runAll s e k).2 i l]
  apply light_cone
  intro j a _
  unfold site at a
  exact (patch j (by omega)).symm

def Periodic (p : Program) (n s : Nat) := 0<s ∧ ∀k,n≤k → p.cmd (k+s)=p.cmd k

variable {p : Program} {n s : Nat}

theorem Periodic.same (h : p.Periodic n s) : p.deck (n+s)=p.deck n := by
  have a (m k : Nat) (l : n≤k) : p.build (k+s) m=p.build k m := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [build,build,show k+s+1=k+1+s by omega,ih _ (by omega),h.2 k l]
  funext j
  rw [deck,deck,a _ n (by omega)]

theorem Periodic.returned (h : p.Periodic n s) (a : Data) (e : Row) (j : Int)
    (l : j≤ -1-↑(p.width 0 (n+s))) :
    right (p.seed a e) (p.ticks 0 (n+s)) j=
    right (p.seed a e) (p.ticks 0 n) (j+↑(p.width 0 (n+s)-p.width 0 n)) := by
  let z := j+↑(p.width 0 (n+s))
  have q := (p.increase n s).1
  have u := (p.runAll a e (n+s)).1 z (by unfold z;omega)
  have v := (p.runAll a e n).1 z (by unfold z;omega)
  rw [atTurn,view,site,h.same] at u
  rw [atTurn,view,site] at v
  rw [right,right,show j+↑(p.ticks 0 (n+s))=
    ↑(p.ticks 0 (n+s))-↑(p.width 0 (n+s))+z by unfold z;omega,
    show j+↑(p.width 0 (n+s)-p.width 0 n)+↑(p.ticks 0 n)=
    ↑(p.ticks 0 n)-↑(p.width 0 n)+z by unfold z;omega]
  exact u.trans v.symm

theorem Periodic.west (h : p.Periodic n s) :
    ∃m r : Nat,0<r ∧ m+r≤p.width 0 (n+s)+2^(2*p.ticks 0 (n+s)) ∧
      ∀a : Data,∀e : Row,∀j : Int,j≤ -1-↑m → p.seed a e (j-r)=p.seed a e j := by
  have h0 := h.1
  have q := p.increase n s
  have v := determines (d:=p.width 0 (n+s)-p.width 0 n) (by omega)
    (t:=p.ticks 0 (n+s)) (s:=p.ticks 0 n) (by omega)
    (h.returned (false,false) (fun _ => false))
  obtain ⟨a,r,l,u,w⟩ := v.repeats
  refine ⟨p.width 0 (n+s)+a,r,l,by omega,?_⟩
  intro a e j k
  have z := w j (by omega)
  rw [seed,seed,if_pos (by omega),if_pos (by omega)] at z ⊢
  exact z

end Rule30.ForwardLoom.Braid.Twin110.Program
