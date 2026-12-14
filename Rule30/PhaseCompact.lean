import Rule30.PhaseDigits

/-!
Only a finite prefix of a phase matters for a finite set of taps.
The compiler can use the least nonnegative residue in place of any
negative phase. It needs only forward Rule 30 evolution in that case.
-/
namespace Rule30.Ruler.Memory
open Packet
open Exit (path engine)
open Weighted (Op cells)

def rep (i : Nat) (z : Int) := (z%↑(2^i:Nat)).toNat

theorem rep_small (i : Nat) (z : Int) : rep i z < 2^i := by
  have p : (0:Int) < ↑(2^i:Nat) := by have : 0 < 2^i := Nat.pow_pos (by decide);omega
  have := Int.emod_lt_of_pos z p
  unfold rep
  omega

theorem wrap (i : Nat) (z : Int) (j : Int) (hj : loc i < j) :
    phase (rep i z) j = phase z j := by
  have p : (0:Int) < ↑(2^i:Nat) := by have : 0 < 2^i := Nat.pow_pos (by decide);omega
  have h := (shift i (↑(rep i z)) (z/↑(2^i:Nat))).1 j hj
  rw [show (↑(rep i z):Int)+↑(2^i:Nat)*(z/↑(2^i:Nat))=z by
    rw [rep,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),Int.emod_add_ediv]] at h
  exact h.symm

def compact (i : Nat) (m : Int) (u : List Op) : Row := fun j =>
  if 0 ≤ j then Exit.prepared (ZeroTest.full u) 1 j
  else if loc i < j then phase (rep i (offset m u.length)) j else background j

theorem short (i : Nat) (m : Int) (u : List Op) (j : Int) (hj : loc i < j) :
    compact i m u j = encode m u j := by
  rw [compact,encode,arm]
  by_cases lo : 0 ≤ j
  · rw [if_pos lo,if_neg (by omega)]
  rw [if_neg lo,if_pos hj,if_pos (by omega),wrap _ _ _ hj]

theorem compact_finite {u : List Op} {h : Int} {n : Nat} (i : Nat) (m : Int)
    (e : Square.Effect u 1 1 n h) :
    (∀ j ≤ loc i, compact i m u j = background j) ∧
    (∀ j ≥ (689:Int)+10432*↑n, compact i m u j = false) := by
  have l := below i
  constructor
  · intro j hj
    rw [compact,if_neg (by omega),if_neg (by omega)]
  · intro j hj
    rw [short _ _ _ _ (by omega)]
    exact (exterior m e).2 j hj

theorem closer {k i : Nat} (h : k < i) : loc i < loc k := by
  induction i with
  | zero => omega
  | succ i ih =>
    have p := order i
    by_cases eq : k=i
    · rwa [eq]
    have := ih (by omega)
    omega

variable {x y : Row} {i : Nat}
theorem scan_congr (p : ∀ j > loc i, x j = y j) : scan x i = scan y i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    have lower := order k
    rw [scan,scan,ih (fun j hj => p j (by omega)),p _ lower]

theorem quiet_congr {b : Bool} (p : ∀ j > loc i, x j = y j) :
    quiet x b i ↔ quiet y b i := by
  have eq (k : Nat) (hk : k < i) : probe x k = probe y k := by
    have c := closer hk
    exact same (a:=loc i+1) (fun j hj => p j (by omega)) _ _ (by omega)
  exact ⟨fun h k hk => (eq k hk).symm.trans (h k hk),fun h k hk => (eq k hk).trans (h k hk)⟩

theorem small_result {u : List Op} {h : Int} {n : Nat} (i : Nat) (m : Int)
    (e : Square.Effect u 1 1 n h) (sz : 2*(m+h).natAbs < 2^i) :
    let y := frame (compact i m u) (384*count n h)
    Has y 0 27 (path false 0) ∧ signedScan y i = m+h ∧
    (quiet y false i ↔ m+h = 0) := by
  obtain ⟨p,q⟩ := result m e
  have eq : ∀ j > loc i, frame (compact i m u) (384*count n h) j =
      frame (encode m u) (384*count n h) j := fun j hj =>
    same (a:=loc i+1) (fun j' hj' => short _ _ _ _ (by omega)) _ _ (by omega)
  refine ⟨?_,?_,(quiet_congr eq).trans (zero_iff q p i (by omega))⟩
  · intro a ha
    have := below i
    rw [eq _ (by omega)]
    exact q _ ha
  · unfold signedScan
    rw [scan_congr eq]
    exact signedScan_ok p i sz

theorem small_runs {u : List Op} {h : Int} {n : Nat} (i : Nat) (m : Int)
    (e : Square.Effect u 1 1 n h) (k : Nat) (hk : k < count n h) :
    Has (frame (compact i m u) (384*k)) 0 27 (path true 0) := by
  have q := (runs m e k (by omega)).2
  rw [decide_eq_true hk] at q
  intro a ha
  have := below i
  rw [same (a:=loc i+1) (fun j hj => short i m u j (by omega)) _ _ (by omega)]
  exact q _ ha

end Rule30.Ruler.Memory
