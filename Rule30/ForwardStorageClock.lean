import Rule30.ForwardStorageState
import Rule30.TwinRelayClock

/-!
Sweep n starts at 2^width − 2(n+1). From that point the latest
writes at all n+1 records appear one by one, two ordinary ticks
apart, in descending index order. At the same elapsed time in the
following sweep the next record receives its decision.
-/
namespace Rule30.Twin.Dual.Storage
open RingScan

def width (n : Nat) := base (n+3)
def finish (n : Nat) := 2^width n
def start (n : Nat) := finish n-2*(n+1)
def stamp (n i : Nat) := start n+2*(n-i)
def frame (x : Tape) (n i : Nat) := atTime x (stamp n i)

variable {n m i k j : Nat}

theorem room (h : i≤n+2) : base i+50≤width n := by unfold width base;omega

theorem wider (h : n≤m) : width n≤width m := by unfold width base;omega

theorem earliest (n : Nat) : stamp n n=start n := by simp [stamp]

theorem end_time (n : Nat) : start n+2*(n+1)=finish n := by
  have a : width n<finish n := Nat.lt_two_pow_self
  have b : 2*(n+1)≤width n := by unfold width base;omega
  unfold start
  omega

theorem last_time (n : Nat) : stamp n 0+2=finish n := by
  rw [stamp,← end_time];omega

theorem reverse_order (h : i<n) : stamp n (i+1)+2=stamp n i := by unfold stamp;omega

theorem same_delay (n i : Nat) :
    stamp (n+1) (i+1)-start (n+1)=stamp n i-start n := by unfold stamp;omega

theorem interval (n : Nat) : finish n<start (n+1) := by
  have a : width n<finish n := Nat.lt_two_pow_self
  have b : 2*(n+1+1)≤width n := by unfold width base;omega
  have t : width n+1≤width (n+1) := by unfold width base;omega
  have u := Nat.pow_le_pow_right (by decide : 0<2) t
  rw [Nat.pow_succ] at u
  unfold finish at *
  unfold start finish
  omega

theorem chronology (a : n<m) (i k : Nat) : stamp n i<stamp m k := by
  have u := Nat.pow_le_pow_right (by decide : 0<2) (wider (show n≤m-1 by omega))
  have v := interval (m-1)
  rw [show m-1+1=m by omega] at v
  have q := end_time n
  unfold finish at v q
  unfold stamp
  omega

theorem date_eq (h : i≤n) : stamp n i=date (width n) (2*(i+1)) := by
  have t := end_time n
  unfold finish at t
  unfold stamp date
  omega

theorem sampled (x : Tape) (h : i≤n) (b : j<width n) :
    frame x n i j=stage x (i+1) j := by
  rw [frame,date_eq h]
  exact observe _ _ _ _ (by unfold width base;omega) b

theorem row_value (x : Tape) (n i j : Nat) :
    frame x n i j=run (row x) (stamp n i) ((stamp n i:Int)-↑j) := by
  rw [frame,atTime,Cascade.frame]
  simp

theorem again (x : Tape) (a : n≤m) (h : i≤n) (b : j<width n) :
    frame x m i j=frame x n i j := by
  rw [sampled _ (by omega) (Nat.lt_of_lt_of_le b (wider a)),sampled _ h b]

/-- Local dynamics from an arbitrary row, valid also after edits. -/
theorem elapsed (y : Tape) (a : n<m) (h : i≤n) (f : i+k≤m) (b : j<width n) :
    atTime y (stamp m (i+k)-stamp n i) j=stage y k j := by
  let z := steps y (2*(i+1))
  have r : stage z (i+1)=y := reverse_cancel _ _
  have prev (l : Nat) (u : l≤j) : y l=atTime z (stamp n i) l :=
    (by rw [show atTime z (stamp n i)=frame z n i by rfl,sampled z h (by omega),r])
  have same (t : Nat) : atTime y t j=atTime (atTime z (stamp n i)) t j := by
    rw [run_eq,run_eq]
    exact local_steps _ _ (fun _ u _ => prev _ u)
  have q := sampled z f (Nat.lt_of_lt_of_le b (wider (Nat.le_of_lt a)))
  rw [same,following,Nat.add_sub_of_le (Nat.le_of_lt (chronology a i (i+k)))]
  rw [show i+k+1=i+1+k by omega,sum,r] at q
  exact q

theorem retained (y : Tape) (a : n<m) (h : i≤n) (b : j<width n) :
    atTime y (stamp m i-stamp n i) j=y j :=
  elapsed y a h (k:=0) (by omega) b

end Rule30.Twin.Dual.Storage
