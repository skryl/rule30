import Rule30.CyclicScanShuttleLoop

/-! A common periodic western tail for periodic schedules. The prefix
lemma lets a finite number of complete returns feed a further receiver. -/
namespace Rule30.CyclicScan.Shuttle
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins preserve readied)
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit join)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
set_option Elab.async false

variable {x y : Row} {f : Schedule} {n s : Nat} {z : Bits}

def Periodic (f : Schedule) (n s : Nat) := 0<s ∧ ∀k,n≤k → f (k+s)=f k

theorem clockStep (f : Schedule) (n k : Nat) : clock f n k<clock f n (k+1) := by
  rw [clock]
  have := (f (n+k)).positive
  omega

theorem clockGrowth (f : Schedule) (n k i : Nat) : clock f n k+i≤clock f n (k+i) := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have := clockStep f n (k+i)
    rw [←Nat.add_assoc k i 1]
    omega

theorem Periodic.same (h : Periodic f n s) : stock f (n+s)=stock f n := by
  have g (d k : Nat) (l : n≤k) (y : Row) : build f (k+s) y d=build f k y d := by
    induction d generalizing k with
    | zero => rfl
    | succ d ih =>
      rw [build,build,h.2 k l,show k+s+1=k+1+s by omega,ih _ (by omega)]
  funext i
  rw [stock,stock,g _ n (by omega)]

theorem Periodic.returning (h : Periodic f n s) (z : Bits) (e : Row)
    (i : Int) (l : i≤ -1-↑(clock f 0 (n+s))) :
    Diagonal.Packets.Ground.right (seed f z e) (clock f 0 (n+s)) i=
      Diagonal.Packets.Ground.right (seed f z e) (clock f 0 n) (i+↑(clock f 0 (n+s)-clock f 0 n)) := by
  have := clockGrowth f 0 n s
  let j := i+↑(clock f 0 (n+s))
  have a := (continuous f z e (n+s)).1 j (by unfold j;omega)
  have b := (continuous f z e n).1 j (by unfold j;omega)
  rw [h.same] at a
  rw [Diagonal.Packets.Ground.right,Diagonal.Packets.Ground.right,show i+↑(clock f 0 (n+s)-clock f 0 n)+↑(clock f 0 n)=j by unfold j;omega]
  exact a.trans b.symm

theorem Periodic.west (h : Periodic f n s) :
    let t := clock f 0 (n+s)
    ∃u d : Nat,0<d ∧ u+d≤t+2^(2*t) ∧
      ∀z : Bits,∀e : Row,∀i : Int,i≤ -1-↑u → seed f z e (i-d)=seed f z e i := by
  have a := clockGrowth f 0 n s
  have b := h.1
  let t := clock f 0 (n+s)
  have r := determines (d:=t-clock f 0 n) (by unfold t;omega)
    (s:=clock f 0 n) (t:=t) (by unfold t;omega) (h.returning (false,false) (fun _ => false))
  obtain ⟨j,d,l,c,w⟩ := r.repeats
  refine ⟨t+j,d,l,by unfold t at *;omega,?_⟩
  intro z e i m
  have p := w i (by unfold t at *;omega)
  simpa only [seed,Twin.attach,if_pos (show i-(d:Int)<0 by omega),
    if_pos (show i<0 by omega)] using p

theorem built {k : Nat} (h : Twin.Station x (build f n y k) z) :
    Twin.Station (run x (clock f n k)) y (state f n z k) := by
  have t (n k : Nat) : clock f n (k+1)=(f n).ticks+clock f (n+1) k := by
    induction k with
    | zero => simp [clock]
    | succ k ih => rw [clock,ih,clock,show n+(k+1)=n+1+k by omega,Nat.add_assoc]
  have q (n k : Nat) (z : Bits) : state f n z (k+1)=state f (n+1) ((f n).transform z) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [state,ih,state,show n+(k+1)=n+1+k by omega]
  induction k generalizing x n z with
  | zero => exact h
  | succ k ih =>
    rw [build] at h
    rw [t,run_add,q]
    exact ih ((f n).returns h)

end Rule30.CyclicScan.Shuttle
