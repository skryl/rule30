import Rule30.NandRelay

/-!
Sparse spacing puts all the storage cells in a single row at
each read or write. In particular the input to the second
sweep is exactly the full output vector of the first sweep.
-/
namespace Rule30.NandPair.Sweep.Array
open Pulse BlockReturn Packet

def key : Nat → Nat
  | 0 => 0
  | k+1 => key k + period (stage (key k))

def loc (i : Nat) := stage (key i)
def address (i : Nat) := left (loc i)

variable {i k n m : Nat}

theorem key_lt (h : i < n) : key i < key n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have a : 0 < period (stage (key n)) := Nat.two_pow_pos _
    rw [key]
    by_cases eq : i=n
    · rw [eq];omega
    have := ih (by omega)
    omega

theorem key_le (h : i ≤ n) : key i ≤ key n := by
  by_cases e : i=n
  · rw [e];omega
  exact Nat.le_of_lt (key_lt (by omega))

theorem loc_le (h : i ≤ n) : loc i ≤ loc n := by
  have u := key_le h
  unfold loc stage
  omega

theorem spacing (h : i < n) : address n+466 ≤ address i := by
  have u := key_lt h
  unfold address left loc stage
  omega

theorem aligned (h : i ≤ n) : period (loc i) ∣ 312*(loc n-loc i) := by
  induction n with
  | zero => rw [show i=0 by omega];simp
  | succ n ih =>
    by_cases eq : i=n+1
    · rw [eq];simp
    have le : i ≤ n := by omega
    have mon := loc_le le
    have d : period (loc i) ∣ period (loc n) :=
      Nat.pow_dvd_pow 2 (by omega : 3+(252+466*loc i) ≤ 3+(252+466*loc n))
    have e : loc (n+1)=loc n+3*period (loc n) := by
      unfold loc stage
      rw [key];unfold stage;omega
    rw [show loc (n+1)-loc i=loc n-loc i+3*period (loc n) by omega,Nat.mul_add]
    exact Nat.dvd_add (ih le)
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd d _) _)

def date (n phase : Nat) := whenAt (loc n) phase (loc n)

theorem later (n phase : Nat) : date n phase+180 < date n (phase+1) :=
  separated (Nat.le_refl _) _ _

theorem gap (n phase : Nat) : date n (phase+1) = date n phase + span (loc n) := by
  unfold date whenAt epoch
  rw [← Nat.add_assoc (3*loc n) phase,Nat.succ_mul (3*loc n+phase)]
  omega

/-- A simultaneous window at a single clock, for the original
data of each selected address. -/
theorem visit (p : Program) (s : Bool) (hi : i ≤ n) (phase : Nat) :
    Trace (seed p s) (loc i) (date n phase) (eval p s (loc i))
      (p (loc i)).1 (p (loc i)).2 := by
  have u := Sweep.visit p s (loc_le hi) phase
  have eq (t : Nat) : Above (address i-1) (cell (seed p s) (date n phase+t))
      (cell (seed p s) (whenAt (loc n) phase (loc i)+t)) := by
    intro j hj
    let base := whenAt (loc n) phase (loc i)+t
    have bound : -(↑(252+466*loc i:Nat):Int) ≤ j := by unfold address left at hj;omega
    have rep (k : Nat) :
        cell (seed p s) (base+k*period (loc i)) j = cell (seed p s) base j := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul,← Nat.add_assoc,period,periodic (blank p s) _ _ _ bound]
        exact ih
    obtain ⟨d,hd⟩ := aligned hi
    have mon := loc_le hi
    rw [show date n phase+t=base+d*period (loc i) by
      rw [Nat.mul_comm d,← hd];unfold base date whenAt clock;omega]
    exact rep _
  constructor
  · exact u.pair.agree (eq _)
  · intro j hj
    exact (u.window j hj).trans (eq _ _ (by unfold address;omega)).symm
  · exact (eq _ _ (by unfold address;omega)).trans u.later
  · exact (eq _ _ (by unfold address;omega)).trans u.copy
  · exact (eq _ _ (by unfold address;omega)).trans u.masked
  exact (eq _ _ (by unfold address;omega)).trans u.restored

private def seek (f : Nat → Slot) (k : Nat) : Nat → Slot
  | 0 => f 0
  | l+1 => if key (l+1) = k then f (l+1) else seek f k l

def spread (f : Nat → Slot) (k : Nat) := seek f k k

theorem found (f : Nat → Slot) (i : Nat) : spread f (key i) = f i := by
  have ge : i ≤ key i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have h : key i < key (i+1) := key_lt (Nat.lt_succ_self i)
      omega
  have e (k : Nat) (le : i ≤ k) : seek f (key i) k = f i := by
    induction k with
    | zero => rw [show i=0 by omega,seek]
    | succ k ih =>
      by_cases eq : i=k+1
      · rw [eq,seek,if_pos rfl]
      rw [seek,if_neg (Nat.ne_of_gt (key_lt (by omega : i<k+1)))]
      exact ih (by omega)
  exact e _ ge

/-- Initialize m+1 storage cells with disjoint data and mask
inputs. The underlying row is fixed for all later cycles. -/
def tape (m : Nat) (f : Nat → Slot) := row (key m+1) (spread f)
def code (m : Nat) (f : Nat → Slot) := encode (key m+1) (spread f)

theorem initialized (f : Nat → Slot) (hi : i ≤ m) :
    code m f (loc i) = ((f i).data,!(f i).second) ∧
    eval (code m f) true (loc i) = !(f i).first := by
  have a := stored (spread f) (Nat.lt_succ_of_le (key_le hi))
  rw [found] at a
  exact a

/-- The whole first result vector appears as the input to the
second sweep. The whole second result vector appears as the input
to the third. All three masks are read at literal sites. -/
theorem vectors (f : Nat → Slot) (hi : i ≤ m) (hn : m ≤ n) :
    let r := tape m f
    let a := address i
    let t := date n 0
    let u := date n 1
    let v := date n 2
    let c := f i
    cell r (t+155) a = c.data ∧
    cell r (t+160) a = (c.data ^^ c.first) ∧
    cell r (u+160) a = (c.data ^^ c.first) ∧
    cell r (u+174) (a+3) = c.second ∧
    cell r (u+179) a = (c.data ^^ c.first ^^ c.second) ∧
    cell r (v+179) a = (c.data ^^ c.first ^^ c.second) ∧
    cell r (v+179) (a+1) = (c.first ^^ c.second) ∧
    cell r (v+180) a = c.data := by
  have e := initialized f hi
  have a := visit (code m f) true (Nat.le_trans hi hn) 0
  have b := visit (code m f) true (Nat.le_trans hi hn) 1
  have c := visit (code m f) true (Nat.le_trans hi hn) 2
  have eq : ∀ x y : Bool, ((!y) ^^ !x) = (x ^^ y) := by decide
  have all := And.intro a.pair.old1 (And.intro a.writes.1 (And.intro b.writes.1
    (And.intro b.controls.2 (And.intro b.later (And.intro c.later (And.intro c.copy c.restored))))))
  simp only [e.1,e.2,two,one,Bool.not_not,eq] at all
  exact all

end Rule30.NandPair.Sweep.Array
