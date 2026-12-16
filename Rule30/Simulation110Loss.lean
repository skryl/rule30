import Rule30.ForwardLoomBraidScanPatch

/-!
A family of distinct, finite Rule 110 inputs that coalesce in one step.
Tile [0,n) by 01 and 011. Each tile starts with a zero and contributes
only ones to the next row, including at both ends. Both tails stay zero
at this step. The collision is on the whole line, not just inside a strip.
-/
namespace Rule30.Simulation110

open ForwardLoom.Braid.Scan (rule110 step110)

def count : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | n+3 => count (n+1) + count n

def tile (d : Int) (x : Row) : Row := fun i =>
  if i ≤ 0 then false else if i < d then true else x (i-d)

def words : Nat → Nat → Row
  | 0, _ => fun _ => false
  | 1, _ => fun _ => false
  | 2, _ => tile 2 (fun _ => false)
  | n+3, k =>
    if k < count (n+1) then tile 2 (words (n+1) k)
    else tile 3 (words n (k-count (n+1)))

def ones (n : Nat) : Row := fun i => decide (0 ≤ i ∧ i < n)

def Fits (n : Nat) (x : Row) : Prop :=
  (∀ i : Int, i ≤ 0 ∨ (n : Int) ≤ i → x i = false) ∧ step110 x = ones n

theorem prepend {x : Row} {n d : Nat} (h : Fits n x) (ok : d=2 ∨ d=3) :
    Fits (n+d) (tile d x) := by
  have z : x 0 = false := h.1 0 (.inl (by omega))
  constructor
  · intro i bound
    unfold tile
    split
    · rfl
    rw [if_neg (by omega)]
    exact h.1 (i-↑d) (.inr (by omega))
  funext i
  by_cases after : (d:Int) < i
  · have a := congrFun h.2 (i-d)
    rw [step110] at a
    rw [step110,tile,if_neg (by omega),if_neg (by omega),
        tile,if_neg (by omega),if_neg (by omega),tile,if_neg (by omega),if_neg (by omega)]
    rw [show i-1-↑d=i-↑d-1 by omega,show i+1-↑d=i-↑d+1 by omega,a]
    simp only [ones, Int.natCast_add]
    congr 1
    apply propext
    omega
  by_cases last : i = (d:Int)
  · subst i
    have free (a : Bool) : rule110 true false a = a := by cases a <;> decide +kernel
    have same := congrFun h.2 0
    have other (a b : Bool) : rule110 a false b = b := by cases a <;> cases b <;> decide +kernel
    rw [step110,z,other,show (0:Int)+1=1 by rfl] at same
    rw [step110,tile,if_neg (by omega),if_pos (by omega),
        tile,if_neg (by omega),if_neg (by omega),Int.sub_self,z,
        tile,if_neg (by omega),if_neg (by omega),show (d:Int)+1-d=1 by omega,free,same]
    simp only [ones, Int.natCast_add]
    congr 1
    apply propext
    omega
  by_cases before : i < 0
  · rw [step110,tile,if_pos (by omega),tile,if_pos (by omega),tile,if_pos (by omega)]
    rw [ones,decide_eq_false (by omega)]
    decide +kernel
  have cases' : (d=2 ∧ (i=0 ∨ i=1)) ∨ (d=3 ∧ (i=0 ∨ i=1 ∨ i=2)) := by omega
  rcases cases' with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩ <;>
    rw [ones,decide_eq_true (by omega)] <;>
    simp [step110,tile,z,rule110] <;> decide +kernel

private theorem empty : Fits 0 (fun _ => false) := by
  refine ⟨fun _ _ => rfl,?_⟩
  funext i
  rw [ones,decide_eq_false (by omega)]
  rw [step110]
  decide +kernel

theorem coalesces (n k : Nat) (h : k < count n) : Fits n (words n k) := by
  match n with
  | 0 => exact empty
  | 1 => simp [count] at h
  | 2 => exact prepend (n:=0) (d:=2) empty (.inl rfl)
  | m+3 =>
    rw [words]
    rw [count] at h
    split
    · exact prepend (d:=2) (coalesces (m+1) k (by assumption)) (.inl rfl)
    · exact prepend (d:=3) (coalesces m _ (by omega)) (.inr rfl)

theorem tailEq {x y : Row} {m d : Nat} (h : Fits m x) (g : Fits m y)
    (pos : d > 0) (e : tile d x = tile d y) : x = y := by
  funext i
  by_cases l : i ≤ 0
  · exact (h.1 i (.inl l)).trans (g.1 i (.inl l)).symm
  have t := congrFun e (i+d)
  simpa [tile,show ¬ i + ↑d ≤ 0 by omega,show ¬ i + ↑d < (d:Int) by omega] using t

private theorem tileNe {x y : Row} {n : Nat} (hx : Fits n x) : tile 2 x ≠ tile 3 y := by
  intro e
  have t := congrFun e 2
  simp [tile,hx.1 0 (.inl (by omega))] at t

theorem distinct (n i j : Nat) (hi : i < count n) (hj : j < count n)
    (e : words n i = words n j) : i = j := by
  match n with
  | 0 | 1 | 2 => simp [count] at hi hj <;> omega
  | m+3 =>
    rw [count] at hi hj
    rw [words,words] at e
    split at e <;> split at e
    · exact distinct (m+1) i j (by omega) (by omega)
        (tailEq (d:=2) (coalesces (m+1) i (by omega)) (coalesces (m+1) j (by omega)) (by decide) e)
    · exact (tileNe (coalesces (m+1) i (by omega)) e).elim
    · exact (tileNe (coalesces (m+1) j (by omega)) e.symm).elim
    · have t := distinct m (i-count (m+1)) (j-count (m+1)) (by omega) (by omega)
        (tailEq (d:=3) (coalesces m _ (by omega)) (coalesces m _ (by omega)) (by decide) e)
      omega

/-- Remove the compulsory first zero. The update now covers [-1,n).
The input may start with a one, but it is still zero outside [0,n). -/
def unpin (n k : Nat) : Row := fun i => words (n+1) k (i+1)

theorem unpin_step {n k : Nat} (h : k < count (n+1)) (i : Int) :
    step110 (unpin n k) i = ones (n+1) (i+1) := by
  rw [← (coalesces _ _ h).2,step110,step110]
  simp only [unpin, show i-1+1=i+1-1 by omega]

theorem unpin_ne {n i j : Nat} (l : i < j) (h : j < count (n+1)) :
    unpin n i ≠ unpin n j := by
  intro e
  have r : words (n+1) i = words (n+1) j := by
    funext x
    simpa [unpin] using congrFun e (x-1)
  have := distinct _ _ _ (by omega) h r
  omega

/-- If the updated strip drops the exterior, the two families also
coincide on readout. The bit immediately to the left distinguishes
the two families on the full output line. -/
def stripWords (n k : Nat) : Row :=
  if k < count (n+1) then unpin n k else words n (k-count (n+1))

theorem strip_step {n k : Nat} (h : k < count (n+3)) (i : Int)
    (l : 0 ≤ i) (r : i < n) : step110 (stripWords n k) i = true := by
  rw [count] at h
  unfold stripWords
  split
  · rw [unpin_step (by assumption),ones,decide_eq_true (by omega)]
  · rw [(coalesces n _ (by omega)).2,ones,decide_eq_true (by omega)]

theorem strip_ne {n i j : Nat} (l : i < j) (h : j < count (n+3)) :
    stripWords n i ≠ stripWords n j := by
  rw [count] at h
  intro e
  unfold stripWords at e
  split at e <;> split at e
  · exact unpin_ne l (by assumption) e
  · have q := unpin_step (n:=n) (k:=i) (by assumption) (-1)
    rw [e,(coalesces n _ (by omega)).2,ones,ones,decide_eq_false (by omega),
        decide_eq_true (by omega)] at q
    contradiction
  · omega
  · have := distinct n (i-count (n+1)) (j-count (n+1)) (by omega) (by omega) e
    omega

/-- From six sites on, five more sites multiply the number of histories
by at least four. No asymptotic estimates or real logarithms are needed. -/
theorem quadruple (m : Nat) : 4*count (m+6) ≤ count (m+6+5) := by
  match m with
  | 0 | 1 | 2 => decide +kernel
  | k+3 =>
    have a := quadruple (k+1)
    have b := quadruple k
    rw [show k+3+6=k+6+3 by omega,show k+6+3+5=k+6+5+3 by omega]
    conv => lhs; rhs; rw [count]
    conv => rhs; rw [count]
    rw [show k+6+1=k+1+6 by omega,show k+6+5+1=k+1+6+5 by omega]
    rw [Nat.mul_add]
    exact Nat.add_le_add a b

/-- A uniform numerical form, including widths between multiples of five.
Raising to the fifth power avoids any use of approximate logarithms. -/
theorem powerBound (m : Nat) : 2^(2*(m+1)) ≤ 64 * (count (m+2))^5 := by
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide +kernel
  | k+9 =>
    have ih := powerBound (k+4)
    have gain := Nat.pow_le_pow_left (quadruple k) 5
    rw [Nat.mul_pow] at gain
    rw [show 2*(k+9+1)=2*(k+4+1)+10 by omega,Nat.pow_add]
    have a := Nat.mul_le_mul_right (2^10) ih
    apply Nat.le_trans a
    rw [show k+4+2=k+6 by omega,show k+9+2=k+6+5 by omega]
    have ratio : 4^5=1024 := by decide +kernel
    rw [ratio] at gain
    rw [show 2^10=1024 by decide +kernel]
    omega

theorem capacityRate {m bits : Nat} (h : count (m+2) ≤ 2^bits) :
    2*(m+1) ≤ 5*bits+6 := by
  have r := Nat.pow_le_pow_left h 5
  have b := Nat.le_trans (powerBound m) (Nat.mul_le_mul_left 64 r)
  rw [← Nat.pow_mul,show 64=2^6 by decide +kernel,← Nat.pow_add] at b
  have q := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp b
  omega


theorem exceeds1024 (m : Nat) : 1024 < count (m+28) := by
  match m with
  | 0 | 1 | 2 => decide +kernel
  | k+3 =>
    have a := exceeds1024 k
    rw [show k+3+28=k+28+3 by omega,count]
    omega

end Rule30.Simulation110
