import Rule30.Cascade

/-!
A control word delivered to a strip moving one site to the right per tick
acts by a unitriangular map over F₂. This holds for arbitrary supplied
boundary traces, including traces which no physical input can generate.
On m cells the 2^m-th power of every such action is the identity.

A consequence for arithmetic: no fixed-width strip can process an
unrestricted binary word LSB-first as fixed packets and produce the bits
of a*x+b for odd a>1. The obstruction applies arbitrarily far above the
low input prefix, even with the entire high suffix supplied to the reader.
-/
namespace Rule30.Arithmetic

abbrev Tape := Nat → Bool
abbrev Signal := Bool × Bool
abbrev Transform := Tape → Tape

def Agree (n : Nat) (u v : Tape) := ∀ i, i < n → u i = v i

def Unitriangular (f : Transform) :=
  ∀ u v i, Agree i u v → (f u i ^^ f v i) = (u i ^^ v i)

theorem Unitriangular.preserve {f : Transform} (h : Unitriangular f)
    {u v : Tape} {n : Nat} (e : Agree n u v) : Agree n (f u) (f v) := by
  intro i hi
  have p := h u v i (fun j hj => e _ (by omega))
  rw [e i hi] at p
  simpa using p

theorem Unitriangular.comp {f g : Transform} (hf : Unitriangular f)
    (hg : Unitriangular g) : Unitriangular (fun u => g (f u)) := by
  intro u v i e
  exact (hg _ _ _ (hf.preserve e)).trans (hf _ _ _ e)

def iterate (f : Transform) : Nat → Transform
  | 0 => id
  | k+1 => fun u => f (iterate f k u)

theorem iterate_add (f : Transform) (a b : Nat) (u : Tape) :
    iterate f (a+b) u = iterate f b (iterate f a u) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg f ih

theorem Unitriangular.power {f : Transform} (h : Unitriangular f) (k : Nat) :
    Unitriangular (iterate f k) := by
  induction k with
  | zero => intro u v i e; rfl
  | succ n ih => exact ih.comp h

theorem Unitriangular.exponent {f : Transform} (h : Unitriangular f) (n : Nat) (u : Tape) :
    Agree n (iterate f (2^n) u) u := by
  induction n generalizing u with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_two, iterate_add]
    intro i hi
    by_cases lt : i < n
    · exact (ih _ i lt).trans (ih u i lt)
    have p := h.power (2^n) _ _ n (ih u)
    have eq (a b c : Bool) (e : (a ^^ b) = (b ^^ c)) : a = c := by
      cases a <;> cases b <;> cases c <;> first | rfl | contradiction
    rw [show i = n by omega]
    exact eq _ _ _ p

theorem Unitriangular.repeats {f : Transform} (h : Unitriangular f)
    (n multiple : Nat) (u : Tape) :
    Agree n (iterate f (2^n * multiple) u) u := by
  induction multiple with
  | zero => intro i _; rfl
  | succ l ih =>
    rw [Nat.mul_succ,iterate_add]
    exact fun i hi => (h.exponent n _ i hi).trans (ih i hi)

def drive (v : Tape) (s : Signal) : Nat → Bool
  | 0 => s.1 || s.2
  | 1 => v 0 || s.1
  | i+2 => v (i+1) || v i

def act (s : Signal) : Transform := fun v i => v i ^^ drive v s i

theorem control (s : Signal) : Unitriangular (act s) := by
  intro u v i e
  have eq : drive u s i = drive v s i := by
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => simp only [drive,e 0 (by omega)]
      | succ i => simp only [drive,e (i+1) (by omega),e i (by omega)]
  simp only [act,eq]
  generalize u i = a
  generalize v i = b
  generalize drive v s i = c
  cases a <;> cases b <;> cases c <;> rfl

def scan (w : List Signal) : Transform := fun v => w.foldl (fun x s => act s x) v

theorem scan_append (w z : List Signal) (v : Tape) :
    scan (w++z) v = scan z (scan w v) := List.foldl_append

theorem packet (w : List Signal) : Unitriangular (scan w) := by
  induction w with
  | nil => intro u v i e; rfl
  | cons s w ih => exact (control s).comp ih

def strip (x : Row) (j : Int) (t : Nat) : Tape := fun i => Cascade.frame x j t i

def edge (x : Row) (j : Int) (t : Nat) : Signal :=
  (Cascade.frame x j t (-1), Cascade.frame x j t (-2))

def trace (x : Row) (j : Int) : Nat → List Signal
  | 0 => []
  | t+1 => trace x j t ++ [edge x j t]

theorem physical (x : Row) (j : Int) (t : Nat) :
    scan (trace x j t) (strip x j 0) = strip x j t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trace,scan_append,ih]
    change act (edge x j t) (strip x j t) = _
    funext i
    unfold act strip
    rw [Cascade.update]
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i =>
        simp only [drive]
        rw [show ((↑(i+1+1) : Int)-1) = ↑(i+1) by omega,
            show ((↑(i+1+1) : Int)-2) = ↑i by omega]


def feed (code : Bool → List Signal) (w : List Bool) : Transform :=
  fun v => w.foldl (fun x b => scan (code b) x) v

private theorem rep (n : Nat) (b : Bool) :
    List.replicate (n+1) b = List.replicate n b ++ [b] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    conv => rhs; lhs; rw [List.replicate_succ]
    rw [List.replicate_succ]
    exact congrArg (List.cons b) ih

theorem feed_same (code : Bool → List Signal) (b : Bool) (N : Nat) (v : Tape) :
    feed code (List.replicate N b) v = iterate (scan (code b)) N v := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [rep]
    change feed code _ v = scan (code b) (iterate (scan (code b)) N v)
    rw [← ih]
    unfold feed
    rw [List.foldl_append]
    rfl

theorem equalize (code : Bool → List Signal) (n multiple : Nat) (v : Tape) :
    Agree n (feed code (List.replicate (2^n * multiple) false) v)
            (feed code (List.replicate (2^n * multiple) true) v) := by
  rw [feed_same,feed_same]
  intro i hi
  exact ((packet _).repeats n multiple v i hi).trans
    ((packet _).repeats n multiple v i hi).symm

def value : List Bool → Nat
  | [] => 0
  | b::w => b.toNat + 2*value w

theorem low (n : Nat) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,value,ih]

theorem high (n : Nat) : value (List.replicate n true) + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,value,Nat.pow_succ]
    change 1 + 2 * _ + 1 = _
    omega

theorem odd_not_dvd {a : Nat} (big : 1 < a) (odd : a%2 = 1) (k : Nat) :
    ¬a ∣ 2^k := by
  induction k with
  | zero =>
    intro h
    have : a ≤ 1 := Nat.le_of_dvd (by decide) (by simpa using h)
    omega
  | succ k ih =>
    rintro ⟨x,h⟩
    rw [Nat.pow_succ] at h
    have h2 := congrArg (fun n : Nat => n%2) h
    change 2^k*2%2=a*x%2 at h2
    rw [Nat.mul_mod a x,odd] at h2
    have xe : x%2=0 := by simpa using h2.symm
    apply ih
    refine ⟨x/2,?_⟩
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
    rw [h,Nat.mul_assoc, show x/2*2=x by omega]

-- If 3 <= a is odd then a never divides a power of two. Choose a common
-- high suffix h so that the two carries fall on opposite sides of 2^k.
theorem separate {a b N k : Nat} (big : 1 < a) (odd : a%2 = 1)
    (ha : a ≤ 2^N) (hb : b < 2^N) (hk : a < 2^k) :
    let h := 2^k/a
    Nat.testBit (a*(2^N*h)+b) (N+k) = false ∧
    Nat.testBit (a*(2^N*h+(2^N-1))+b) (N+k) = true := by
  let h := 2^k/a
  let d := 2^k%a
  have pos : 0 < a := by omega
  have de : d+a*h=2^k := Nat.mod_add_div _ _
  have pd : 0 < d := Nat.pos_of_ne_zero fun e => odd_not_dvd big odd k (Nat.dvd_of_mod_eq_zero e)
  have small : d < a := Nat.mod_lt _ pos
  have q : 0 < 2^N := Nat.pow_pos (by decide)
  have pivot : a*(2^N*h) + 2^N*d = 2^(N+k) := by
    rw [Nat.pow_add,← de,Nat.mul_add,Nat.mul_left_comm a,Nat.add_comm]
  have step : a*(2^N-1)+a=2^N*a := by
    rw [← Nat.mul_succ,show Nat.succ ((2:Nat)^N-1)=2^N by omega,Nat.mul_comm]
  have u : 2^N ≤ 2^N*d := by simpa using Nat.mul_le_mul_left (2^N) pd
  have l : 2^N*d+2^N ≤ 2^N*a := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ small
  have upper : 2^N*a+2^N ≤ 2^(N+k) := by
    rw [← Nat.mul_succ,Nat.pow_add]
    exact Nat.mul_le_mul_left _ hk
  constructor
  · apply Nat.testBit_lt_two_pow
    change a*(2^N*h)+b < _
    omega
  · change Nat.testBit (a*(2^N*h+(2^N-1))+b) _ = true
    rw [Nat.mul_add,Nat.testBit_to_div_mod]
    have atBit : (a*(2^N*h)+a*(2^N-1)+b)/2^(N+k) = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [atBit]
    rfl

def snapshot (n : Nat) (v : Tape) : Fin n → Bool := fun i => v i.val

/-- No m-cell carry state with two fixed boundary packets can compute
arbitrary binary affine multiplication with odd multiplier > 1.

The adversary chooses a low input length N, a target bit N+k and a
common high input h. Even knowing all three, one cannot choose a code,
initial strip and readout working on all low words of length N. In
particular any common continuation after the low bits can be absorbed
into the reader by the prefix preservation lemma. The gap k above the
prefix can exceed any prescribed finite lookback. -/
theorem no_odd_multiplier {a : Nat} (big : 1 < a) (odd : a%2 = 1)
    (b m gap : Nat) :
    ∃ N k h : Nat, gap < k ∧ gap < N ∧
      ∀ (code : Bool → List Signal) (v : Tape) (read : (Fin m → Bool) → Bool),
      ¬∀ w : List Bool, w.length = N →
        read (snapshot m (feed code w v)) =
          (a*(2^N*h+value w)+b).testBit (N+k) := by
  let k := gap+a+1
  let r := gap+a+b+1
  let N := 2^m*r
  have bound : r ≤ N := by
    have pos : 1 ≤ 2^m := Nat.pow_pos (by decide)
    simpa [N] using Nat.mul_le_mul_right r pos
  have ng : gap < N := by unfold r at bound; omega
  have kg : gap < k := by unfold k; omega
  have n2 : N < 2^N := Nat.lt_two_pow_self
  have k2 : k < 2^k := Nat.lt_two_pow_self
  have ha : a ≤ 2^N := by unfold r at bound; omega
  have hb : b < 2^N := by unfold r at bound; omega
  have hk : a < 2^k := by unfold k at *; omega
  let h := 2^k/a
  refine ⟨N,k,h,kg,ng,?_⟩
  intro code v read ok
  have eq : snapshot m (feed code (List.replicate N false) v) =
      snapshot m (feed code (List.replicate N true) v) := by
    funext i
    exact equalize code m r v i.val i.isLt
  have left := ok (List.replicate N false) (List.length_replicate ..)
  have right := ok (List.replicate N true) (List.length_replicate ..)
  have hv : value (List.replicate N true) = 2^N-1 := by
    have := high N
    omega
  obtain ⟨lo,hi⟩ := separate big odd ha hb hk
  rw [low,Nat.add_zero,lo] at left
  rw [hv,hi] at right
  rw [eq,right] at left
  contradiction

/-- The accelerated Collatz step on an odd n = 2x+1 sends it to 3x+2. -/
theorem no_odd_collatz (m gap : Nat) :
    ∃ N k h : Nat, gap < k ∧ gap < N ∧
      ∀ (code : Bool → List Signal) (v : Tape) (read : (Fin m → Bool) → Bool),
      ¬∀ w : List Bool, w.length = N →
        read (snapshot m (feed code w v)) =
          (3*(2^N*h+value w)+2).testBit (N+k) :=
  no_odd_multiplier (a:=3) (by decide) (by decide) 2 m gap

end Rule30.Arithmetic
