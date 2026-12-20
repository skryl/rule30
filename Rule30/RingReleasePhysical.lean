import Rule30.RingReleaseRead

/-!
One finite patch between blank exteriors. A new gate is presented at
each opening. At the following clock date its logical write appears
in the new register and toggles every earlier register. Each read is
one raw cell on the same ray at all later clock dates of this run.
-/
namespace Rule30.RingRelease
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1000000

def start (f : Program) (n : Nat) := row (board f n)
def budget (n k : Nat) := size n+2*k+2
def opening (n k : Nat) := date (budget n k) (delay k)
def clock (n k : Nat) := date (budget n k+1) (delay k+1)
def site (n k j : Nat) : Int := ↑(clock n k)-↑(target n j)
def bit (x : Row) (n k j : Nat) := run x (clock n k) (site n k j)

theorem patch (f : Program) (n : Nat) (i : Int) (h : i>0 ∨ i≤-↑(size n)) :
    start f n i=false := by
  rw [start,row]
  split
  · rfl
  exact finite _ _ _ (by omega)

theorem room {n k : Nat} (u : k<n) : delay k+1≤size n :=
  Nat.le_trans (Nat.le_of_lt (fits k)) (longer u)

theorem target_lt {j n : Nat} (h : j<n) : target n j<size n := by
  have := earlier h;unfold target;omega

theorem sameRay {i j k n : Nat} (h : i<j) (b : j<n) : site n k i<site n k j := by
  have := earlier h;have := earlier b;unfold site target;omega

theorem opens {n k : Nat} (u : k<n) : opening n k<clock n k :=
  (wait dark (budget n k) (budget n k+1) (delay k) 0
    (by have := room u;unfold budget;omega) (by omega) (by unfold budget;omega)).1

theorem beforeNext {n k : Nat} (u : k+1<n) : clock n k<opening n (k+1) := by
  have a : budget n (k+1)=budget n k+1+1 := by unfold budget;omega
  have b : budget n k+1<2^(budget n k+1) := Nat.lt_two_pow_self
  have := room u
  have h : size n<budget n k := by unfold budget;omega
  rw [clock,opening,a,date,date,Nat.pow_succ 2 (budget n k+1)]
  omega

theorem precedes {n k l : Nat} (a : k≤l) (b : l<n) : opening n k<clock n l := by
  induction l with
  | zero => rw [show k=0 by omega];exact opens b
  | succ l ih =>
    by_cases e : k=l+1
    · rw [e];exact opens b
    exact Nat.lt_trans (ih (by omega) (by omega)) (Nat.lt_trans (beforeNext b) (opens b))

theorem raw (f : Program) {n k j : Nat} (l : j≤k) (u : k<n) :
    bit (start f n) n k j=value f j (k+1) := by
  have d := room u
  have p := target_lt (show j<n by omega)
  have e := observe (board f n) (budget n k+1) (delay k+1) (target n j)
    (by unfold budget;omega) (by unfold budget;omega)
  simp only [atTime,Cascade.frame,Int.zero_add] at e
  exact e.trans (read _ _ _ _ l u)

theorem write (f : Program) {n k : Nat} (u : k<n) :
    bit (start f n) n k k=(((f k).x && (f k).y) ^^ (f k).z) :=
  (raw _ (Nat.le_refl _) u).trans (latest f k)

theorem update (f : Program) {n k j : Nat} (l : j≤k) (u : k+1<n) :
    bit (start f n) n (k+1) j=
      (bit (start f n) n (k+1) (k+1) ^^ bit (start f n) n k j) := by
  rw [raw f (by omega) u,write f u,raw f l (by omega),value,if_pos (by omega)]
  rfl

end Rule30.RingRelease
