import Rule30.TransitDriftQueue
import Rule30.TransitDriftRing
import Rule30.PacketSpatial

/-!
Sampling once every p ticks also rules out a persistent glider
if the returning strip is at least 2p cells wide. No intervening
observations are required. The step can be any shift d with |d|<p.
-/
namespace Rule30.Transit.Drift
open Diagonal.Packets.Spatial (cancel)

def block (x : Row) (o : Int) (p : Nat) (d : Int) (k : Nat) (i : Int) :=
  run x (k*p) (o+k*d+i)

variable {x : Row} {o d i a : Int} {p k m : Nat}

theorem link (h : ∀ j, i<j → j≤i+2*p →
    block x o p d k j=block x o p d (k+m) j)
    (u : block x o p d (k+1) (i+p-d)=block x o p d (k+m+1) (i+p-d)) :
    block x o p d k i=block x o p d (k+m) i := by
  unfold block
  apply cancel (t:=p)
  · intro j l g
    rw [Int.add_assoc (o+k*d),Int.add_assoc (o+↑(k+m:Nat)*d)]
    exact h (i+j) (by omega) (by omega)
  rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,←run_add,←run_add]
  unfold block at u
  rw [Nat.succ_mul,Nat.succ_mul,Int.natCast_add (k+m),Int.natCast_add k,
    Int.natCast_one,Int.add_mul (↑k),Int.one_mul,Int.add_mul (↑(k+m:Nat)),Int.one_mul,
    show o+(k*d+d)+(i+p-d)=o+k*d+i+p by omega,
    show o+(↑(k+m:Nat)*d+d)+(i+p-d)=o+↑(k+m:Nat)*d+i+p by omega] at u
  exact u

theorem extend {T : Nat} (lo : -(p:Int)<d) (hi : d<p)
    (agree : ∀ k≥T, ∀ i : Int, 0≤i → i<2*p → block x o p d k i=block x o p d (k+m) i)
    (n : Nat) (u : T≤k) :
    block x o p d k (-↑n)=block x o p d (k+m) (-↑n) := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases z : n=0
    · exact agree k u _ (by omega) (by omega)
    have v (j : Int) (a : -(n:Int)<j) (b : j<2*p) (l : Nat) (e : T≤l) :
        block x o p d l j=block x o p d (l+m) j := by
      by_cases y : 0≤j
      · exact agree l e _ y b
      rw [show j= -↑(-j).toNat by omega]
      exact ih _ (by omega) e
    apply link
    · exact fun j l g => v j l (by omega) k u
    rw [show k+m+1=k+1+m by omega]
    exact v _ (by omega) (by omega) (k+1) (by omega)

theorem strobe (e : Center.Edge x a) (lo : -(p:Int)<d) (hi : d<p)
    (T : Nat) (pos : 0<m) :
    ¬(∀ k≥T, ∀ i : Int, 0≤i → i<2*p → block x o p d k i=block x o p d (k+m) i) := by
  intro f
  let k := T+(a-o).toNat
  have ahead (v : Nat) : (v:Int)≤v*d+↑(v*p:Nat) := by
    have g := Int.mul_le_mul_of_nonneg_left (show 1≤d+p by omega)
      (show (0:Int)≤v by omega)
    rw [Int.mul_one,Int.mul_add] at g
    rw [Int.natCast_mul]
    exact g
  let i := a-↑((k+m)*p:Nat)-(o+↑(k+m:Nat)*d)
  have l : i≤0 := by
    have u := ahead (k+m)
    unfold i;omega
  have v := extend lo hi f (-i).toNat (Nat.le_add_right T (a-o).toNat)
  change block x o p d k _=block x o p d (k+m) _ at v
  rw [show -↑(-i).toNat=i by omega,block,block,
    show o+↑(k+m:Nat)*d+i=a-↑((k+m)*p:Nat) by unfold i;omega,
    (e.after _).1] at v
  have bad : o+k*d+i<a-↑(k*p:Nat) := by
    have z := ahead m
    unfold i
    rw [Nat.add_mul k m,Int.natCast_add (k*p),Int.natCast_add k m,Int.add_mul (k:Int) m d]
    omega
  rw [(e.after _).2 _ bad] at v
  contradiction

end Rule30.Transit.Drift
