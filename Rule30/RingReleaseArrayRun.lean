import Rule30.RingReleaseArray

/-! A common schedule for every row and every column of the
memory array. Register j uses a single ray throughout. When a
clock repeats, the current value is still present, even if the
clock chosen for a read is arbitrarily late. -/
namespace Rule30.RingRelease.Array
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1200000

def length (n m : Nat) := edge n m+size n+2
def epoch (n m k : Nat) := length n m+2*k
def offer (n m k : Nat) := date (epoch n m k) (delay k)
def tick (n m k : Nat) := date (epoch n m k+1) (delay k+1)
def tap (n j i : Nat) := base n j+target n i
def view (n m : Nat) (f : Fields) (k j i : Nat) :=
  run (line n m f) (tick n m k) (↑(tick n m k)-↑(tap n j i))
def readAt (n m : Nat) (f : Fields) (k j : Nat) := view n m f k j 0

variable {n m j k i : Nat}

theorem openFirst (m : Nat) (u : k<n) : offer n m k<tick n m k :=
  (wait dark (epoch n m k) (epoch n m k+1) (delay k) 0
    (by have := room u;unfold epoch length;omega) (by omega)
    (by unfold epoch length;omega)).1

theorem next (m : Nat) (u : k+1<n) : tick n m k<offer n m (k+1) := by
  have a : epoch n m (k+1)=epoch n m k+1+1 := by unfold epoch;omega
  have b : epoch n m k+1<2^(epoch n m k+1) := Nat.lt_two_pow_self
  have := room u
  have h : size n<epoch n m k := by unfold epoch length;omega
  rw [tick,offer,a,date,date,Nat.pow_succ 2 (epoch n m k+1)]
  omega

theorem ordered (m : Nat) {l : Nat} (a : k<l) (u : l<n) : tick n m k<tick n m l := by
  induction l with
  | zero => omega
  | succ l ih =>
    have b := Nat.lt_trans (next m u) (openFirst m u)
    rcases Nat.eq_or_lt_of_le (show k≤l by omega) with rfl|h
    · exact b
    exact Nat.lt_trans (ih h (by omega)) b

theorem range (a : j<m) (i : Nat) (b : i<n) : tap n j i<edge n m := by
  have := inside n a;have := target_lt b;unfold tap;omega

theorem apart (n : Nat) {j r : Nat} (a : j<r) (b : i<n) (l : Nat) :
    tap n j i<tap n r l := by
  have h := range a i b
  unfold tap base at *
  omega

theorem sample (f : Fields) (a : j<m) (u : k<n) (b : i≤k) :
    view n m f k j i=value (f j) i (k+1) := by
  have d := room u
  have l := target_lt (show i<n by omega)
  have h := range a i (show i<n by omega)
  have r := observe (seed n m f) (epoch n m k+1) (delay k+1) (tap n j i)
    (by unfold epoch length;omega) (by unfold epoch length;omega)
  simp only [atTime,Cascade.frame,Int.zero_add] at r
  exact r.trans ((portion f a _ d _ l).trans (read _ _ _ _ b u))

theorem returnAt (f : Fields) (a : j<m) (u : k<n) (b : i≤k) (w : Nat) :
    let d := tick n m k+w*2^edge n m
    run (line n m f) d (↑d-↑(tap n j i))=value (f j) i (k+1) := by
  have h := range a i (show i<n by omega)
  have e (t : Nat) :
      run (line n m f) t (↑t-↑(tap n j i))=steps (seed n m f) t (tap n j i) := by
    simpa only [line,atTime,Cascade.frame,Int.zero_add] using congrFun (run_eq (seed n m f) t) (tap n j i)
  rw [←sample f a u b,view,e]
  dsimp only
  rw [e]
  induction w with
  | zero => rw [Nat.zero_mul,Nat.add_zero]
  | succ w ih => rw [Nat.succ_mul,←Nat.add_assoc,cyclic _ _ _ _ h,ih]

theorem init (f : Fields) (a : j<m) (u : 0<n) :
    readAt n m f 0 j=product (f j 0) :=
  (sample f a u (Nat.le_refl _)).trans (latest _ _)

theorem change (f : Fields) (a : j<m) (u : k+1<n) :
    readAt n m f (k+1) j=(product (f j (k+1)) ^^ readAt n m f k j) := by
  rw [readAt,readAt,sample _ a u (by omega),sample _ a (by omega) (by omega),value,if_pos (by omega)]

end Rule30.RingRelease.Array
