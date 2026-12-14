import Rule30.TwinRelayClock
import Rule30.DualOrbit

/-!
Dates are predetermined and strictly increasing. The parameter h
adds room to observe a diagnostic at any specified finite number of
future packets. All unedited runs use h=0 unless otherwise stated.
-/
namespace Rule30.Twin.Dual
open RingScan

def width (h r : Nat) := Loop.span (3*(h+1)+r)
def sample (h r : Nat) := if r=0 then 0 else Loop.clock (3*(h+1)+r)+3*(h+1)
def tick (h k : Nat) := sample h (6*k)
def view (p : Program) (s : Pair) (h k : Nat) := atTime (input p s) (tick h k)

theorem observed (x : Tape) (h r i : Nat) (a : i<width h r) :
    atTime x (sample h r) i=passes x r i := by
  by_cases b : r=0
  · subst r;rw [sample,if_pos rfl,run_eq];rfl
  have e : steps (atTime x (Loop.clock (3*(h+1)+r))) (3*(h+1)) i=
      steps (passes x (3*(h+1)+r)) (3*(h+1)) i :=
    local_steps _ _ (fun _ _ _ => Loop.clock_read _ _ _ (by unfold width at *;omega))
  rw [sample,if_neg b,← following,run_eq,e,Nat.add_comm (3*(h+1)) r,passes_add,cancel]

theorem rising (h r : Nat) : sample h r<sample h (r+1) := by
  rw [sample,sample,if_neg (show r+1≠0 by omega)]
  by_cases b : r=0
  · rw [if_pos b];omega
  rw [if_neg b,← Nat.add_assoc]
  exact Nat.add_lt_add_right (Loop.increasing _) _

theorem increasing (h m n : Nat) (l : m≤n) : sample h m≤sample h n := by
  obtain ⟨r,t⟩ := Nat.exists_eq_add_of_le l
  subst n
  clear l
  induction r with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans ih (Nat.le_of_lt (rising _ _))

theorem forward (h k : Nat) : tick h k<tick h (k+1) :=
  Nat.lt_of_lt_of_le (rising _ _) (increasing _ _ _ (by omega))

theorem room (h k r : Nat) : address k+110≤width h (6*k+r) := by
  unfold width address Loop.span
  omega

theorem enough (h k n : Nat) (a : n≤h+1) : address (k+n)+40≤width h (6*k) := by
  unfold width address Loop.span
  omega

theorem seen (p : Program) (s : Pair) (h k i : Nat) (a : i<width h (6*k)) :
    view p s h k i=stage p s k i := observed _ _ _ _ a

theorem physical (p : Program) (s : Pair) (h k i : Nat) :
    view p s h k i=run (row (input p s)) (tick h k) (↑(tick h k)-↑i) := by
  rw [view,atTime,Cascade.frame]
  simp

theorem read_ports {x y : Tape} {i n : Nat} (a : i+40≤n)
    (e : ∀ j<n,x j=y j) : ports x i=ports y i := by
  rw [ports,ports,e _ (by omega),e _ (by omega)]

variable (p : Program) (s : Pair) (h k : Nat)

theorem value : ports (view p s h k) (address k)=eval p s k := by
  have a : address k+110≤width h (6*k) := room h k 0
  exact (read_ports (n:=width h (6*k)) (by omega) (seen p s h k)).trans
    (invariant _ _ _).read

theorem update :
    ports (view p s h (k+1)) (address (k+1))=p k (ports (view p s h k) (address k)) := by
  rw [value,value,eval]

theorem instruction (j : Nat) (a : j<30) :
    view p s h k (address k+40+j)=word (compile (p k)) j := by
  have b : address k+110≤width h (6*k) := room h k 0
  rw [seen _ _ _ _ _ (by omega)]
  exact (running _ _ _).data j a

theorem unread (t : Pair) (i : Nat) (l : address k+40≤i) (a : i<width h (6*k)) :
    view p s h k i=view p t h k i := by
  rw [seen _ _ _ _ _ a,seen _ _ _ _ _ a,same_stream _ _ _ _ _ l]

end Rule30.Twin.Dual
