import Rule30.Plan.Planes

/-!
Compress a finite right exterior by the information it sends left in the
right-moving frame. Coordinates, times and input rows are unrestricted.
This justifies the algorithm underlying the search, independently of its
particular machine implementation and numerical results.
-/
namespace Rule30.Plan.Boundary
open Planes

/-- At time t look t sites to the right of the original site. -/
def col (x : Row) (i : Int) (t : Nat) := run x t (i+t)

def drive (x : Row) (i : Int) (t : Nat) := col x i t || col x (i+1) t

theorem update (x : Row) (i : Int) (t : Nat) :
    col x i (t+1) = (col x i t ^^ drive x (i+1) t) := by
  simp only [col, drive, run, step, localRule]
  congr 2 <;> first | omega | (congr 1 <;> omega)

structure Key where
  near : Nat → Bool
  pulse : Nat → Bool

/-- All bits outside the finite cone are zeroed. The near column is one
bit longer than the pulse exactly when n is odd. -/
def clip (n : Nat) (k : Key) : Key :=
  ⟨fun t => if 2*t < n then k.near t else false,
   fun t => if 2*t+1 < n then k.pulse t else false⟩

def key (x : Row) (i : Int) (n : Nat) : Key := clip n ⟨col x i, drive x i⟩

def trace (b : Bool) (d : Nat → Bool) : Nat → Bool
  | 0 => b
  | t+1 => trace b d t ^^ d t

def push (n : Nat) (b : Bool) (k : Key) : Key :=
  let a := trace b k.pulse
  clip (n+1) ⟨a, fun t => a t || k.near t⟩

private theorem ext {k h : Key} (a : ∀ t, k.near t = h.near t)
    (b : ∀ t, k.pulse t = h.pulse t) : k = h := by
  cases k
  cases h
  congr 1
  · exact funext a
  · exact funext b

/-- Grouping long exteriors by their short prefix can be done directly on keys. -/
theorem shorten (x : Row) (i : Int) {m n : Nat} (h : m ≤ n) :
    clip m (key x i n) = key x i m := by
  apply ext <;> intro t <;> simp only [key, clip] <;> split <;>
    simp_all [show 2*t < m → 2*t < n by omega, show 2*t+1 < m → 2*t+1 < n by omega]

theorem trace_eq (x : Row) (i : Int) (n t : Nat) (ht : 2*t < n+1) :
    trace (x i) (key x (i+1) n).pulse t = col x i t := by
  induction t with
  | zero => simp [trace, col, run]
  | succ t ih =>
    rw [trace, update, ih (by omega)]
    simp [key, clip, show 2*t+1 < n by omega]

/-- The two possible extensions of a class depend only on its key. -/
theorem prepend (x : Row) (i : Int) (n : Nat) :
    key x i (n+1) = push n (x i) (key x (i+1) n) := by
  apply ext
  · intro t
    by_cases h : 2*t < n+1
    · have e := trace_eq x i n t h
      simpa [key, push, clip, h] using e.symm
    · simp [key, push, clip, h]
  · intro t
    by_cases h : 2*t+1 < n+1
    · have e := trace_eq x i n t (by omega)
      simp only [key, clip, push, if_pos h, if_pos (show 2*t < n by omega), drive] at e ⊢
      rw [e]
    · simp only [key, push, clip, if_neg h]

def summarize : List Bool → Key
  | [] => ⟨fun _ => false, fun _ => false⟩
  | b::bs => push bs.length b (summarize bs)

/-- A right-to-left fold computes the key from precisely n exterior bits. -/
theorem summarize_slice (x : Row) (i : Int) (n : Nat) :
    summarize (slice x i n) = key x i n := by
  induction n generalizing i with
  | zero => apply ext <;> simp [summarize, slice, key, clip]
  | succ n ih => rw [slice, summarize, length_slice, ih, prepend]

/-- For any driving signal, each desired output fixes exactly one new
initial bit. The exact-block search uses this at each left extension. -/
theorem force (d : Nat → Bool) (t : Nat) (b target : Bool) :
    trace b d t = target ↔ b = (target ^^ trace false d t) := by
  have h : trace b d t = (b ^^ trace false d t) := by
    induction t with
    | zero => simp [trace]
    | succ t ih => rw [trace, trace, ih, Bool.xor_assoc]
  rw [h]
  cases b <;> cases target <;> cases trace false d t <;> decide

/-- Exact coverage invariant for any implementation of the finite table. -/
def Complete (n : Nat) (keys : Key → Prop) :=
  ∀ k, keys k ↔ ∃ w : List Bool, w.length = n ∧ summarize w = k

theorem empty_complete : Complete 0 (fun k => k = summarize []) := by
  intro k
  simp [eq_comm]

/-- Prepend both possible bits to one representative of every key.
Merging identical results does not lose any exterior. -/
theorem extend_complete {n : Nat} {keys next : Key → Prop} (h : Complete n keys)
    (extend : ∀ k, next k ↔ ∃ b v, keys v ∧ push n b v = k) :
    Complete (n+1) next := by
  intro k
  rw [extend]
  constructor
  · rintro ⟨b, v, hv, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (h v).mp hv
    exact ⟨b::w, by simp [hw], by rw [summarize, hw]⟩
  · rintro ⟨w, hw, rfl⟩
    cases w with
    | nil => simp at hw
    | cons b w =>
      have len := Nat.succ.inj hw
      exact ⟨b, summarize w, (h _).mpr ⟨w, len, rfl⟩, by rw [summarize, len]⟩

private theorem carry {x y : Row} {i : Int} {n : Nat} (eq : key x i n = key y i n)
    (k : Nat) (left : ∀ j, i-k ≤ j → j < i → x j = y j) :
    key x (i-k) (n+k) = key y (i-k) (n+k) := by
  induction k with
  | zero => simpa using eq
  | succ k ih =>
    rw [show n+(k+1) = n+k+1 by omega, prepend, prepend y, show i-↑(k+1)+1 = i-k by omega,
      left _ (by omega) (by omega), ih (fun j hj => left j (by omega))]

/-- The right exterior begins at i. Matching keys suffice when the observed
window's cone ends at or before i+n and its left edge starts in the common
data. No condition is imposed on sites outside the cone. -/
theorem preserves {x y : Row} {i origin : Int} {n t width : Nat}
    (eq : key x i n = key y i n)
    (left : ∀ j, origin - t ≤ j → j < i → x j = y j)
    (starts : origin + width ≤ i + t) (ends : origin + width + t ≤ i + n) :
    slice (run x t) origin width = slice (run y t) origin width := by
  apply List.ext_getElem
  · simp
  intro k hk hk'
  rw [get_slice, get_slice]
  simp only [length_slice] at hk
  let j : Int := origin+k-t
  let d := (i-j).toNat
  have hj : i-d = j := by unfold d j; omega
  have ht : 2*t < n+d := by unfold d j; omega
  have e := carry eq d (fun p lo hi => left p (by unfold j at hj; omega) hi)
  have point := congrArg (fun q => q.near t) e
  simp only [key, clip, if_pos ht, hj, col, j, Int.sub_add_cancel] at point
  exact point

/-- With a data prefix of length d and output d+extra, only t+extra right
cells are needed. For the pilot, d = (n+1)b and extra = nb. -/
theorem pass_window {x y : Row} {d extra t : Nat}
    (eq : key x d (t+extra) = key y d (t+extra))
    (left : ∀ j, -(t:Int) ≤ j → j < d → x j = y j) (clock : extra ≤ t) :
    slice (run x t) 0 (d+extra) = slice (run y t) 0 (d+extra) :=
  preserves eq (fun j lo => left j (by omega)) (by omega) (by omega)

end Rule30.Plan.Boundary
