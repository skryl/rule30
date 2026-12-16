import Rule30.PentaTollSwiftBootEast

/-! Two globally time-periodic Rule 30 rows agreeing on a western
half-line coincide. Consequently the exact eastern map of a
closed receiver has no cycle of length greater than one, even
on arbitrary infinite eastern inputs. This does not rule out
periodicity of one observed contact. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Attach
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (Determined determines)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

variable {x y : Row} {d n : Nat}

theorem leftCycle (h : run x d=x) (l : 0<d) (j : Int) :
    ∃p : Nat,0<p ∧ ∀i : Int,i≤j → x (i-↑p)=x i := by
  let a := j+↑(2^(2*d):Nat)
  have g : Determined x a (2*d) := by
    apply determines (s:=0) (d:=d) l (by omega)
    intro i _
    rw [right,right,h,run,Int.natCast_zero,Int.add_zero]
  obtain ⟨s,p,k,u,r⟩ := g.repeats
  exact ⟨p,k,fun i f => r i (by unfold a;omega)⟩

theorem unique (h : run x d=x) (l : 0<d) (g : run y n=y) (r : 0<n)
    (a : Int) (e : ∀i : Int,i<a → x i=y i) : x=y := by
  have next (j : Int) (prev : ∀i : Int,i<j → x i=y i) : x j=y j := by
    obtain ⟨p,u,b⟩ := leftCycle h l j
    obtain ⟨q,v,c⟩ := leftCycle g r j
    calc
      x j = x (j-↑p) := (b j (by omega)).symm
      _ = y (j-↑p) := prev _ (by omega)
      _ = y (j-↑p-↑q) := (c _ (by omega)).symm
      _ = x (j-↑p-↑q) := (prev _ (by omega)).symm
      _ = x (j-↑q) := by rw [show j-↑p-↑q=j-↑q-↑p by omega,b _ (by omega)]
      _ = y (j-↑q) := prev _ (by omega)
      _ = y j := c j (by omega)
  have f (k : Nat) : ∀i : Int,i<a+↑k → x i=y i := by
    induction k with
    | zero => simpa using e
    | succ k ih =>
      intro i u
      exact next i (fun j z => ih _ (by omega))
  funext i
  exact f (i-a+1).toNat i (by omega)

theorem Closed.fixed (h : Closed y d) (l : 0<d) (u : East)
    (r : 0<n) (q : iterate y d u n=u) : step y d u=u := by
  let z := board y false u
  have a : run z (d*n)=z := by
    unfold z
    rw [h.orbit,q]
  have b : run (run z d) (d*n)=run z d := by
    rw [←run_add,Nat.add_comm,run_add,a]
  have f : ∀i : Int,i<220 → run z d i=z i := by
    intro i v
    simpa only [Nat.mul_one,Nat.mul_zero,run] using h.repeat u u 1 0 i v
  have w := unique b (Nat.mul_pos l r) a (Nat.mul_pos l r) 220 f
  exact (congrArg east w).trans (extract y false u)

theorem Closed.stationary (h : Closed y d) (l : 0<d) (u : East) (j k : Nat) (v : j<k)
    (q : iterate y d u k=iterate y d u j) :
    iterate y d u (j+1)=iterate y d u j := by
  rw [iterate]
  apply h.fixed l _ (show 0<k-j by omega)
  have w := h.orbit (iterate y d u j) (k-j)
  rw [←h.orbit u j,←run_add,←Nat.mul_add,show j+(k-j)=k by omega,h.orbit,q] at w
  have g := congrArg east w
  rw [extract,extract] at g
  exact g.symm

end Rule30.Penta.Toll.Swift.Hold.Boot.Attach
