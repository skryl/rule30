import Rule30.ForwardChainOrbit
import Rule30.TwinRelayClock

/-!
Sweep n replays all records through n. One more record joins the
following sweep. Each sweep uses only ordinary ticks of Rule 30.
The prescribed dates depend on record lengths and no data bits.
-/
namespace Rule30.Twin.Dual.Chain
open RingScan

def width (p : Program) (n r : Nat) := base p (n+2)+n*n+r

def stamp (p : Program) (n r : Nat) := date (width p n r) r

def frame (p : Program) (s : Bool) (n r : Nat) := atTime (seed p s) (stamp p n r)

variable (p : Program)

theorem next_time (n r : Nat) : stamp p n r<stamp p n (r+1) := by
  have a := increasing p (n+2)
  exact (wait dark _ _ _ 0 (by unfold width;omega)
    (by unfold width;omega) (by unfold width;omega)).1

theorem chain_time (n : Nat) {r t : Nat} (h : r≤t) : stamp p n r≤stamp p n t := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (Nat.le_of_lt (next_time p n k))

theorem next_sweep (n : Nat) : stamp p n (n+5)<stamp p (n+1) 0 := by
  have a := spread p (show n+2<n+1+2 by omega)
  have h : width p n (n+5)<width p (n+1) 0 := by
    unfold width
    rw [Nat.succ_mul,Nat.mul_succ]
    omega
  have u := Nat.pow_le_pow_right (by decide : 0<2) (show width p n (n+5)+1≤width p (n+1) 0 from h)
  rw [Nat.pow_succ] at u
  have b := Nat.pow_pos (n:=width p n (n+5)) (by decide : 0<2)
  unfold stamp date
  omega

theorem room {i n : Nat} (a : i≤n) (r : Nat) :
    base p i+(p i).width≤width p n r := by
  have t := ordered p (show i+1≤n+2 by omega)
  rw [base] at t
  unfold width
  omega

theorem wider {n m : Nat} (a : n≤m) (r : Nat) : width p n r≤width p m r := by
  have b := ordered p (show n+2≤m+2 by omega)
  have c := Nat.mul_le_mul a a
  unfold width
  omega

theorem read_at (s : Bool) (n r j : Nat) (a : j<width p n r) :
    frame p s n r j=stage p s r j := observe _ _ _ _ (by unfold width;omega) a

theorem on_row (s : Bool) (n r j : Nat) :
    frame p s n r j=run (row (seed p s)) (stamp p n r) ((stamp p n r:Int)-↑j) := by
  rw [frame,atTime,Cascade.frame]
  simp

theorem elapsed (y : Tape) (n r k j : Nat) (a : j<width p n r) :
    atTime y (stamp p n (r+k)-stamp p n r) j=passes y k j := by
  induction k generalizing j with
  | zero => rw [Nat.add_zero,Nat.sub_self,run_eq];rfl
  | succ k ih =>
    have e := chain_time p n (show r≤r+k by omega)
    have u := next_time p n (r+k)
    have t : ∀ z : Tape,atTime z (stamp p n (r+k+1)-stamp p n (r+k)) j=scan z j := by
      intro z
      exact (wait z _ _ _ _ (by unfold width;omega)
        (by unfold width;omega) (by unfold width at *;omega)).2
    rw [← Nat.add_assoc,show stamp p n (r+k+1)-stamp p n r=
      (stamp p n (r+k)-stamp p n r)+(stamp p n (r+k+1)-stamp p n (r+k)) by omega,
      ← following,t,passes]
    exact same_prefix (fun _ h => ih _ h) _ a

theorem retained (y : Tape) {n m : Nat} (a : n≤m) (r j : Nat) (h : j<width p n r) :
    atTime y (stamp p m r-stamp p n r) j=y j := by
  have q := wider p a r
  have t : stamp p n r≤stamp p m r := by
    unfold stamp date
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) q) _
  let x := steps y r
  have old (i : Nat) (u : i≤j) : y i=atTime x (stamp p n r) i := by
    rw [stamp,observe _ _ _ _ (by unfold width;omega) (by omega),
      show x=steps y r by rfl,reverse_cancel]
  have same (k : Nat) : atTime y k j=atTime (atTime x (stamp p n r)) k j := by
    rw [run_eq,run_eq]
    exact local_steps _ _ (fun _ l _ => old _ l)
  rw [same,following,Nat.add_sub_of_le t,stamp,
    observe _ _ _ _ (by unfold width;omega) (by omega),show x=steps y r by rfl,reverse_cancel]

end Rule30.Twin.Dual.Chain
