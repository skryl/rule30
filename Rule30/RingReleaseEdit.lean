import Rule30.RingReleasePin

/-!
A diagnostic on the actual orbit. One physical edit at the opening
changes the outcome of this write and every older register at every
remaining clock date. Registers added afterwards keep their values.
-/
namespace Rule30.RingRelease
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1100000

def trial (f : Program) (n k : Nat) (v : Bool) : Row := fun i =>
  if i=contact n k then !v else run (start f n) (opening n k) i

def result (f : Program) (n k : Nat) (v : Bool) (l j : Nat) :=
  run (trial f n k v) (clock n l-opening n k) (site n l j)

theorem only (f : Program) {n k : Nat} (h : k<n) (i : Int) :
    trial f n k (!(f k).z) i≠run (start f n) (opening n k) i ↔ i=contact n k := by
  by_cases e : i=contact n k
  · rw [e,trial,if_pos rfl,operand _ h];simp
  rw [trial,if_neg e];simp [e]

theorem east (f : Program) (n t : Nat) (i : Int) (e : ↑t<i) :
    run (start f n) t i=false := by
  have q := Cascade.ahead _ 0 (blank (board f n)) t (↑t-i) (by omega)
  rw [Cascade.frame,show (0:Int)+↑t-(↑t-i)=i by omega] at q
  exact q

theorem opening_eq (f : Program) {k n : Nat} (h : k<n) (i : Nat) (l : i<size n) :
    run (start f n) (opening n k) (↑(opening n k)-↑i)=passes (board f n) (delay k) i := by
  have b := room h
  simpa only [atTime,Cascade.frame,Int.zero_add] using
    observe (board f n) (budget n k) (delay k) i (by unfold budget;omega) (by unfold budget;omega)

theorem compare (f : Program) {k n : Nat} (h : k<n) (v : Bool)
    (i : Int) (l : ↑(opening n k)-↑(size n)<i) :
    trial f n k v i=run (start (inject f k v) n) (opening n k) i := by
  by_cases b : ↑(opening n k)<i
  · rw [trial,if_neg (by unfold contact;omega),east _ _ _ _ b,east _ _ _ _ b]
  let r := (↑(opening n k)-i).toNat
  have m : r<size n := by unfold r;omega
  rw [show i=↑(opening n k)-↑r by unfold r;omega,trial,contact,
     opening_eq _ h _ m,opening_eq _ h _ m,changed _ h]
  split <;> rename_i e
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem cone {x y : Row} {p : Int} (h : ∀i>p,x i=y i) (t : Nat) (i : Int) (l : p+↑t<i) :
    run x t i=run y t i := by
  induction t generalizing i with
  | zero => exact h i (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem future (f : Program) {n k l j : Nat} (h : k≤l) (r : l<n) (s : j≤l) (v : Bool) :
    result f n k v l j=value (inject f k v) j (l+1) := by
  have a := precedes h r
  have b := target_lt (show j<n by omega)
  rw [result,cone (compare f (by omega : k<n) v) _ _ (by unfold site;omega),←run_add,
    Nat.add_sub_of_le (Nat.le_of_lt a)]
  exact raw _ s r

theorem redirect (f : Program) {k l : Nat} (h : k≤l) (j : Nat) :
    value (inject f k (!(f k).z)) j (l+1)=
    (value f j (l+1) ^^ decide (j≤k)) := by
  have initial (n : Nat) (b : n≤k) : value (inject f k (!(f k).z)) j n=value f j n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [value,value,ih (by omega),show inject f k (!(f k).z) n=f n by rw [inject,if_neg (by omega)]]
  induction l with
  | zero =>
    have b : k=0 := by omega
    subst k
    by_cases e : j≤0 <;> simp [value,e,inject,product,Bool.xor_assoc]
  | succ l ih =>
    by_cases p : k=l+1
    · subst k
      conv => rhs; rw [value]
      rw [value,initial _ (by omega),inject,if_pos rfl]
      split <;> rename_i e
      · simp [e,product,Bool.xor_assoc]
      simp [e]
    conv => rhs; rw [value]
    rw [value,ih (by omega),show inject f k (!(f k).z) (l+1)=f (l+1)
      by rw [inject,if_neg (by omega)]]
    split
    · simp [Bool.xor_assoc]
    rw [decide_eq_false (by omega),Bool.xor_false]

theorem causal (f : Program) {n k l j : Nat} (h : k≤l) (r : l<n) (s : j≤l) :
    result f n k (!(f k).z) l j≠bit (start f n) n l j ↔ j≤k := by
  rw [future f h r s,redirect _ h,raw _ s r]
  by_cases b : j≤k <;> simp [b]

end Rule30.RingRelease
