import Rule30.PrizeWindows

/-!
A lifting lemma for digit decision trees in two coprime radices.
A function of degree at most d is a sum of terms, each depending
on at most d groups of digits. Its square depends termwise on at
most 2d groups. A constraint with one completion in every coordinate
preserves averages of all those terms when there are more than 2d
groups. Vanishing on the constraint therefore implies vanishing on
the whole grid. The proof uses integer sums only.
-/
namespace Rule30.PrizeRadix
abbrev Point := Nat → Nat

variable {n i j d e a : Nat} {f g z : Point → Int}

def total (v : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total v n + v n

private theorem sum_const (b : Int) (a : Nat) :
    total (fun _ => b) a = a * b := by
  induction a with
  | zero => simp [total]
  | succ a ih => simp [total, ih, Int.add_mul]

private theorem sum_add (v w : Nat → Int) (a : Nat) :
    total (fun k => v k + w k) a = total v a + total w a := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [total, ih]; omega

private theorem sum_mul (v : Nat → Int) (a : Nat) (b : Int) :
    total (fun k => v k * b) a = total v a * b := by
  induction a with
  | zero => simp [total]
  | succ a ih => rw [total, ih, total, Int.add_mul]

private theorem sum_swap (v : Nat → Nat → Int) (a n : Nat) :
    total (fun k => total (v k) n) a = total (fun j => total (fun k => v k j) a) n := by
  induction n with
  | zero => simp [total, sum_const]
  | succ n ih =>
    simp only [total, sum_add, ih]

private theorem sum_le {v : Nat → Int} (pos : ∀ k, 0 ≤ v k) (k : Nat) (lt : k < a) :
    v k ≤ total v a := by
  have nn (m : Nat) : 0 ≤ total v m := by
    induction m with
    | zero => exact Int.le_refl _
    | succ m ih => rw [total]; exact Int.add_nonneg ih (pos _)
  induction a with
  | zero => omega
  | succ a ih =>
    rw [total]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|less
    · have := nn k
      omega
    have := ih less
    have := pos a
    omega

def put (x : Point) (i a : Nat) : Point := fun j => if i = j then a else x j

private theorem exchange (x : Point) (ne : i ≠ j) (u v : Nat) :
    put (put x i u) j v = put (put x j v) i u := by
  funext k
  unfold put
  split <;> split <;> first | rfl | omega

private def grid (a : Nat) (f : Point → Int) : Nat → Point → Int
  | 0,x => f x
  | n+1,x => total (fun k => grid a f n (put x n k)) a

private theorem grid_add (a : Nat) (f g : Point → Int) (n : Nat) (x : Point) :
    grid a (fun y => f y + g y) n x = grid a f n x + grid a g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [grid, ih, sum_add]

private theorem grid_zero (a n : Nat) (x : Point) : grid a (fun _ => 0) n x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [grid, ih, sum_const]

private theorem pull (x : Point) (later : n ≤ i) :
    total (fun k => grid a f n (put x i k)) a =
    grid a (fun y => total (fun k => f (put y i k)) a) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [grid]
    rw [sum_swap]
    simp only [exchange x (show i ≠ n by omega), ih (later:=by omega)]

private theorem cancel (x : Point) (inside : i < n)
    (free : ∀ y, total (fun k => f (put y i k)) a = 0) :
    grid a f n x = 0 := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [grid]
    by_cases eq : i = n
    · subst i
      rw [pull x (Nat.le_refl _)]
      simp only [free, grid_zero]
    simp [ih (inside:=by omega),sum_const]

private theorem grid_square (a : Nat) (f : Point → Int) (n : Nat) (x : Point)
    (ok : ∀ i < n, x i < a) : f x * f x ≤ grid a (fun y => f y * f y) n x := by
  induction n generalizing x with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [grid]
    have same : put x n (x n) = x := by
      funext j
      by_cases h : n = j <;> simp [put,h]
    have nn (k : Nat) : 0 ≤ grid a (fun y => f y * f y) n (put x n k) := by
      apply Int.le_trans _ (ih _ (by
        intro i hi
        simpa [put,show n ≠ i by omega] using ok i (by omega)))
      rw [←Int.natAbs_mul_self]
      omega
    have h := sum_le nn (x n) (ok n (by omega))
    rw [same] at h
    exact Int.le_trans (ih x (fun i le => ok i (by omega))) h

/-- Each term has a list of at most d relevant coordinates. -/
inductive Degree (d : Nat) : (Point → Int) → Prop where
  | term {f : Point → Int} (s : List Nat) (size : s.length ≤ d)
      (free : ∀ i, i ∉ s → ∀ y u, f (put y i u) = f y) : Degree d f
  | add {f g : Point → Int} : Degree d f → Degree d g → Degree d (fun x => f x + g x)

theorem Degree.mul (left : Degree d f) (right : Degree e g) :
    Degree (d+e) (fun x => f x * g x) := by
  induction left with
  | add _ _ ih jh =>
    simp only [Int.add_mul]
    exact ih.add jh
  | @term f s small free =>
    induction right with
    | add _ _ ih jh =>
      simp only [Int.mul_add]
      exact ih.add jh
    | term t le hold =>
      apply Degree.term (s++t) (by rw [List.length_append];omega)
      intro i out x u
      simp only [List.mem_append,not_or] at out
      rw [free i out.1,hold i out.2]

private theorem missing (s : List Nat) (lt : s.length < n) : ∃ i < n, i ∉ s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases has : n ∈ s
    · obtain ⟨i,low,free⟩ := ih (s.erase n) (by
        rw [List.length_erase_of_mem has]
        have := List.length_pos_of_mem has
        omega)
      rw [List.mem_erase_of_ne (show i ≠ n by omega)] at free
      exact ⟨i,by omega,free⟩
    exact ⟨n,by omega,has⟩

/-- The signed test z sums to zero along every line of the grid. -/
def Balanced (a n : Nat) (z : Point → Int) :=
  ∀ i < n, ∀ y, total (fun k => z (put y i k)) a = 0

private theorem vanish (low : d < n) (deg : Degree d f) (test : Balanced a n z)
    (x : Point) : grid a (fun y => z y * f y) n x = 0 := by
  induction deg with
  | add _ _ ih jh =>
    simp only [Int.mul_add,grid_add,ih,jh,Int.add_zero]
  | term s le hold =>
    obtain ⟨i,lt,out⟩ := missing s (by omega : s.length < n)
    apply cancel x lt
    intro y
    simp only [hold i out, sum_mul, test i lt y, Int.zero_mul]

/-- A zero of f is required only where the test differs from 1.
For one completing digit per coordinate, use 1-a there and 1 elsewhere. -/
theorem lift (low : 2*d < n) (deg : Degree d f) (test : Balanced a n z)
    (hit : ∀ y, z y ≠ 1 → f y = 0) (x : Point) (ok : ∀ i < n, x i < a) :
    f x = 0 := by
  have eq : (fun y => z y * (f y * f y)) = fun y => f y * f y := by
    funext y
    by_cases h : z y = 1
    · simp [h]
    simp [hit y h]
  have zero := vanish (by omega : d+d < n) (deg.mul deg) test x
  rw [eq] at zero
  have h := grid_square a f n x ok
  rw [zero] at h
  have nn : 0 ≤ f x * f x := by rw [←Int.natAbs_mul_self]; omega
  exact (Int.mul_eq_zero.mp (Int.le_antisymm h nn)).elim id id

variable {b c p q u v r w R N : Nat}

private theorem avoid {i j : Nat} (cop : Nat.gcd a c = 1) (lt : i < j) (small : j < a)
    (eq : (b+c*i)%a = (b+c*j)%a) : False := by
  have h := congrArg (fun t : Nat => (t:Int)) eq.symm
  dsimp only at h
  rw [Int.ofNat_emod,Int.ofNat_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero] at h
  have diff : b+c*j=b+c*i+c*(j-i) := by
    rw [Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le (Nat.le_of_lt lt)]
  rw [diff,Int.natCast_add,Int.add_comm,Int.add_sub_cancel,←Int.ofNat_emod] at h
  have dv : a ∣ c*(j-i) := Nat.dvd_of_mod_eq_zero (Int.ofNat_inj.mp h)
  rw [←Nat.dvd_gcd_mul_iff_dvd_mul,cop,Nat.one_mul] at dv
  have := Nat.le_of_dvd (show 0 < j-i by omega) dv
  omega

private theorem solve (pos : 0 < a) (cop : Nat.gcd a c = 1) (b : Nat) (small : v < a) :
    ∃ i < a, (b+c*i)%a = v := by
  obtain ⟨i,j,lt,le,eq⟩ := Cascade.duplicate a
    (fun k => if k<a then (b+c*k)%a else v) (fun k => by
      dsimp only
      split
      · exact Nat.mod_lt _ pos
      exact small)
  rw [if_pos (by omega)] at eq
  split at eq
  · exact False.elim (avoid cop lt (by omega) eq)
  exact ⟨i,by omega,eq⟩

private theorem sum_congr {u v : Nat → Int} (same : ∀ i < a, u i = v i) :
    total u a = total v a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [total,total,ih (fun i h => same _ (by omega)),same a (by omega)]

private theorem spike (a b i : Nat) : total (fun k => if k=i then 1-(a:Int) else 1) b =
    (b:Int) - (if i<b then a else 0) := by
  induction b with
  | zero => simp [total]
  | succ b ih => rw [total,ih]; split <;> split <;> split <;> omega

/-- The first n digits in base b, restricted to an alphabet of size a. -/
def encode (b a : Nat) (x : Point) : Nat → Nat
  | 0 => 0
  | n+1 => encode b a x n + b^n * (x n % a)

private theorem unchanged (x : Point) (le : n ≤ i) (u : Nat) :
    encode b a (put x i u) n = encode b a x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [encode,encode,ih (by omega)]
    simp [put,show i ≠ n by omega]

private theorem linear (x : Point) (lt : i < n) (u : Nat) :
    encode b a (put x i u) n = encode b a (put x i 0) n + b^i * (u % a) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [encode,encode]
    by_cases eq : i=n
    · subst i
      rw [unchanged x (Nat.le_refl _),unchanged x (Nat.le_refl _)]
      simp [put]
    rw [ih (by omega),Nat.add_right_comm]
    simp [put,eq]

private def check (a b R u n : Nat) (x : Point) : Int :=
  if (u+R*encode b a x n)%a=0 then 1-(a:Int) else 1

private theorem balanced (pos : 0 < a) (base : Nat.gcd a b = 1)
    (step : Nat.gcd a R = 1) (u n : Nat) : Balanced a n (check a b R u n) := by
  intro i lt x
  have cop : Nat.gcd a (R*b^i) = 1 := by
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one step]
    exact Nat.gcd_pow_right_of_gcd_eq_one base
  let c := u + R * encode b a (put x i 0) n
  obtain ⟨j,small,hit⟩ := solve pos cop c pos
  have sp := spike a a j
  rw [if_pos small] at sp
  have eq : ∀ k < a, check a b R u n (put x i k) = if k=j then 1-(a:Int) else 1 := by
    intro k valid
    rw [check,linear x lt k,Nat.mod_eq_of_lt valid,Nat.mul_add,←Nat.add_assoc,
      ←Nat.mul_assoc R]
    change (if (c+R*b^i*k)%a=0 then 1-(a:Int) else 1) = _
    by_cases e : k=j
    · rw [e,if_pos hit,if_pos rfl]
    have miss : (c+R*b^i*k)%a ≠ 0 := by
      intro bad
      rcases Nat.lt_or_gt_of_ne e with h|h
      · exact avoid cop h small (bad.trans hit.symm)
      exact avoid cop h valid (hit.trans bad.symm)
    rw [if_neg miss,if_neg e]
  rw [sum_congr eq,sp,Int.sub_self]

def digit (p k t : Nat) := t / p^k % p

private theorem split_digit (pos : 0 < p) (low : v < p^r) (t k : Nat) :
    digit p k (v+p^r*t) = if k<r then digit p k v else digit p (k-r) t := by
  unfold digit
  split
  · rename_i lt
    have dv : p^k * p ∣ p^r := by rw [←Nat.pow_succ]; exact Nat.pow_dvd_pow _ lt
    rw [←Nat.mod_mul_right_div_self,←Nat.mod_mod_of_dvd _ dv,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt low,Nat.mod_mul_right_div_self]
  · rename_i ge
    rw [show p^k=p^r * p^(k-r) by rw [←Nat.pow_add,Nat.add_sub_of_le (by omega)],
      ←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.pow_pos pos),
      Nat.div_eq_of_lt low,Nat.zero_add]

private theorem space (pos : 0 < a) (fits : a ≤ b) (x : Point) (n : Nat) :
    encode b a x n < b^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h := Nat.mul_le_mul_left (b^n) (Nat.lt_of_lt_of_le (Nat.mod_lt (x n) pos) fits)
    rw [Nat.mul_succ] at h
    rw [encode,Nat.pow_succ]
    omega

private theorem one_digit (pos : 0 < a) (fits : a ≤ p^w) (radix : 0 < p)
    (k n : Nat) : ∃ j, ∀ i, i ≠ j → ∀ (x : Point) u,
      digit p k (encode (p^w) a (put x i u) n) = digit p k (encode (p^w) a x n) := by
  induction n with
  | zero => exact ⟨0, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    have small (y : Point) : encode (p^w) a y n < p^(w*n) := by
      rw [Nat.pow_mul]; exact space pos fits _ _
    obtain ⟨j,free⟩ := ih
    by_cases lt : k < w*n
    · refine ⟨j,fun i ne x u => ?_⟩
      rw [encode,encode,←Nat.pow_mul,split_digit radix (small _),split_digit radix (small _),
        if_pos lt,if_pos lt,free _ ne]
    refine ⟨n,fun i ne x u => ?_⟩
    rw [encode,encode,←Nat.pow_mul,split_digit radix (small _),split_digit radix (small _),
      if_neg lt,if_neg lt]
    simp [put,ne]

/-- A digit probe as used in a decision tree. Every digit function is
constant off one group when a collection of digit groups varies. -/
def ReadsOne (p : Nat) (t : Point → Nat) :=
  ∀ k, ∃ j, ∀ i, i ≠ j → ∀ (x : Point) u, digit p k (t (put x i u)) = digit p k (t x)

private theorem high_groups (pos : 0 < a) (fits : a ≤ p^w) (radix : 0 < p)
    (low : v < p^r) (n : Nat) : ReadsOne p (fun x => v+p^r*encode (p^w) a x n) := by
  intro k
  obtain ⟨j,free⟩ := one_digit pos fits radix (k-r) n
  refine ⟨j,fun i ne x u => ?_⟩
  simp only [split_digit radix low, free _ ne]

private theorem low_digits (radix : 0 < p) (n h : Nat) :
    ReadsOne p (fun x => encode p p x n + p^n*h) := by
  intro k
  obtain ⟨j,free⟩ := one_digit radix (w:=1) (by simp) radix k n
  rw [Nat.pow_one] at free
  refine ⟨j,fun i ne x u => ?_⟩
  dsimp only
  rw [split_digit radix (space radix (Nat.le_refl _) _ _),
      split_digit radix (space radix (Nat.le_refl _) _ _), free _ ne]

/-- An exact padded radix-p decision tree of depth at most d.
A node can choose any digit and has one subtree per possible answer. -/
inductive Query (p : Nat) : Nat → (Nat → Int) → Prop where
  | const (d : Nat) (v : Int) : Query p d (fun _ => v)
  | ask {d : Nat} {f : Nat → Nat → Int} (k : Nat)
      (children : ∀ i < p, Query p d (f i)) :
      Query p (d+1) (fun t => f (digit p k t) t)

private theorem constant (d : Nat) (v : Int) : Degree d (fun _ => v) :=
  .term [] (Nat.zero_le _) (by intros; rfl)

private theorem degree_sum {u : Nat → Point → Int} (h : ∀ i < n, Degree d (u i)) :
    Degree d (fun x => total (fun i => u i x) n) := by
  induction n with
  | zero => exact constant _ _
  | succ n ih => exact (ih (fun i hi => h _ (by omega))).add (h n (by omega))

private theorem choose_sum (u : Nat → Int) (n j : Nat) :
    total (fun i => u i * (if i=j then 1 else 0)) n = if j<n then u j else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    by_cases eq : n=j
    · subst j; simp
    rw [if_neg eq,Int.mul_zero,Int.add_zero]
    split <;> split <;> first | rfl | omega

theorem Query.degree {t : Point → Nat} {F : Nat → Int}
    (h : Query p d F) (radix : 0 < p) (reads : ReadsOne p t) :
    Degree d (fun x => F (t x)) := by
  induction h with
  | const => exact constant _ _
  | @ask d F k children ih =>
    obtain ⟨j,free⟩ := reads k
    let term (i : Nat) (x : Point) := F i (t x) * (if i=digit p k (t x) then 1 else 0)
    have hit (i : Nat) (lt : i < p) : Degree (d+1) (term i) := by
      apply (ih i lt).mul
      apply Degree.term [j] (by simp)
      intro l out x u
      simp only [List.mem_singleton] at out
      rw [free l out]
    have same : (fun x => total (fun i => term i x) p) =
        fun x => F (digit p k (t x)) (t x) := by
      funext x
      unfold term
      rw [choose_sum (fun i => F i (t x)) p (digit p k (t x))]
      exact if_pos (Nat.mod_lt _ radix)
    exact same ▸ degree_sum hit

private theorem sum_split (u : Nat → Int) (a b : Nat) :
    total u (a+b) = total u a + total (fun i => u (i+a)) b := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    rw [←Nat.add_assoc,total,ih,Nat.add_comm a b]
    simp only [total,Int.add_assoc]

private theorem rectangles (u : Nat → Int) (a b : Nat) :
    total (fun k => total (fun j => u (j+a*k)) a) b = total u (a*b) := by
  induction b with
  | zero => simp [total]
  | succ b ih => rw [total,ih,Nat.mul_succ,←sum_split]

private theorem grid_same (x : Point)
    (same : ∀ y : Point, (∀ i, n ≤ i → y i=x i) → f y=g y) :
    grid a f n x = grid a g n x := by
  induction n generalizing x with
  | zero => exact same x (fun _ _ => rfl)
  | succ n ih =>
    rw [grid,grid]
    apply sum_congr
    intro k _
    apply ih
    intro y tail
    apply same
    intro i large
    rw [tail _ (by omega)]
    simp [put,show n≠i by omega]

private theorem flatten (p n : Nat) (v : Nat → Int) (x : Point) :
    grid p (fun y => v (encode p p y n)) n x = total v (p^n) := by
  induction n generalizing x v with
  | zero => simp [grid,encode,total]
  | succ n ih =>
    rw [grid,Nat.pow_succ,←rectangles]
    apply sum_congr
    intro k inRange
    rw [←ih (fun i => v (i+p^n*k)) (put x n k)]
    apply grid_same
    intro y tail
    rw [encode,tail _ (Nat.le_refl _)]
    simp [put,Nat.mod_eq_of_lt inRange]

private theorem sum_mod {v w : Nat → Int} (h : ∀ i, v i % p = w i % p) (a : Nat) :
    total v a % p = total w a % p := by
  induction a with
  | zero => rfl
  | succ a ih => rw [total,total,Int.add_emod,ih,h,←Int.add_emod]

private theorem grid_mod (h : ∀ x, f x % p = g x % p) (a n : Nat) (x : Point) :
    grid a f n x % p = grid a g n x % p := by
  induction n generalizing x with
  | zero => exact h _
  | succ n ih =>
    rw [grid,grid]
    exact sum_mod (fun _ => ih _) _

private theorem grid_degree (a n : Nat) (x : Point) {u : Point → Point → Int}
    (h : ∀ y, Degree d (u y)) : Degree d (fun t => grid a (fun y => u y t) n x) := by
  induction n generalizing x with
  | zero => exact h _
  | succ n ih => exact degree_sum (fun _ _ => ih _)

/-- Integer window test. A low-digit sum divisible by p gets weight
1-p. Every other point gets weight 1. Thus line sums vanish and all
weights agree with 1 modulo p. -/
def window (F : Nat → Int) (p n u : Nat) :=
  grid p (fun y => check p 1 1 0 n y * F (encode p p y n + u)) n (fun _ => 0)

private theorem window_mod (F : Nat → Int) (p n u : Nat) :
    window F p n u % p = total (fun i => F (i+u)) (p^n) % p := by
  rw [window,← flatten p n _ (fun _ => 0)]
  apply grid_mod
  intro x
  rw [check]
  split
  · rw [Int.mul_emod,Int.sub_emod,Int.emod_self,Int.sub_zero,Int.emod_emod,←Int.mul_emod,
      Int.one_mul]
  rw [Int.one_mul]

def Computes (p d N : Nat) (F : Nat → Int) :=
  ∃ G, Query p d G ∧ ∀ u < N, G u = F u

variable {F : Nat → Int}

/-- Vanishing on a full aligned input block, by the first tree. -/
theorem aligned (radix : 0 < p) (tree : Computes p d N F)
    (fits : u + p^(d+1) ≤ N) (dv : p^(d+1) ∣ u) :
    window F p (d+1) u = 0 := by
  obtain ⟨G,h,eq⟩ := tree
  obtain ⟨t,rfl⟩ := dv
  have same : (fun x => F (encode p p x (d+1)+p^(d+1)*t)) =
      fun x => G (encode p p x (d+1)+p^(d+1)*t) := by
    funext x
    have := space radix (Nat.le_refl _) x (d+1)
    exact (eq _ (by omega)).symm
  have low := h.degree radix (low_digits radix (d+1) t)
  rw [← same] at low
  exact vanish (Nat.lt_succ_self d) low (balanced radix (Nat.gcd_one_right _)
    (Nat.gcd_one_right _) 0 (d+1)) _

private theorem fits_high (pos : 0 < a) (fits : a ≤ q^w)
    (spaceN : q^(r+w*n) ≤ N) (ok : u+a ≤ q^r) (y : Point) :
    u+q^r*encode (q^w) a y n+a ≤ N := by
  rw [Nat.pow_add,Nat.pow_mul] at spaceN
  have h := Nat.mul_le_mul_left (q^r) (space pos fits y n)
  rw [Nat.mul_succ] at h
  omega

/-- Remove the alignment restriction by varying 2e+1 disjoint groups
of digits of the other radix, each large enough to span all residues. -/
theorem slide (base : 0 < p) (other : 0 < q) (cop : Nat.gcd p q = 1)
    (first : Computes p d N F) (second : Computes q e N F)
    (width : p^(d+1) ≤ q^w) (spaceN : q^(r+w*(2*e+1)) ≤ N)
    (low : u+p^(d+1) ≤ q^r) : window F p (d+1) u = 0 := by
  let a := p^(d+1)
  let m := 2*e+1
  let vec := encode (q^w) a
  let atY (y : Point) := u + q^r * vec y m
  let G (y : Point) := window F p (d+1) (atY y)
  have pos : 0 < a := Nat.pow_pos base
  have valid (y : Point) : atY y + a ≤ N := fits_high pos width spaceN low y
  have deg : Degree e G := by
    obtain ⟨H,h,correct⟩ := second
    apply grid_degree
    intro x
    let v := encode p p x (d+1)
    have small : v<a := space base (Nat.le_refl _) _ _
    have within : v+u < q^r := by unfold a at small; omega
    have raw := h.degree other (high_groups pos width other within m)
    have change : (fun y => F (v+atY y)) =
        fun y => H (v+u+q^r*encode (q^w) a y m) := by
      funext y
      rw [Nat.add_assoc]
      exact (correct _ (by change v+atY y < N; have := valid y; omega)).symm
    rw [←change] at raw
    simpa only [Nat.zero_add] using (constant 0 (check p 1 1 0 (d+1) x)).mul raw
  have unit : Nat.gcd a q = 1 := Nat.gcd_pow_left_of_gcd_eq_one cop
  have test := balanced pos (Nat.gcd_pow_right_of_gcd_eq_one (k:=w) unit)
      (Nat.gcd_pow_right_of_gcd_eq_one (k:=r) unit) u m
  have hit (y : Point) (ne : check a (q^w) (q^r) u m y ≠ 1) : G y = 0 := by
    apply aligned base first (valid y)
    exact Nat.dvd_of_mod_eq_zero (Classical.byContradiction fun bad => ne (if_neg bad))
  have h := lift (Nat.lt_succ_self (2*e)) deg test hit (fun _ => 0) (fun _ _ => pos)
  have blank (j : Nat) : encode (q^w) a (fun _ => 0) j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [encode,ih]
  simpa [G,atY,vec,blank] using h

private theorem telescope (F : Nat → Int) (u n : Nat) :
    F u + total (fun i => F (i+(u+1))) n =
    total (fun i => F (i+u)) n + F (n+u) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,←Int.add_assoc,ih,show n+(u+1)=n+1+u by omega]

/-- The first block of q^r labels is periodic with lag p^(d+1).
The labels are bits encoded as integers. -/
theorem period (base : 1 < p) (other : 0 < q) (cop : Nat.gcd p q = 1)
    (bits : ∀ t, F t = 0 ∨ F t = 1)
    (first : Computes p d N F) (second : Computes q e N F)
    (width : p^(d+1) ≤ q^w) (spaceN : q^(r+w*(2*e+1)) ≤ N)
    (small : u+p^(d+1) < q^r) : F (u+p^(d+1)) = F u := by
  have weight (t : Nat) (low : t+p^(d+1) ≤ q^r) :
      total (fun i => F (i+t)) (p^(d+1)) % p = 0 := by
    rw [←window_mod,slide (by omega) other cop first second width spaceN low]
    simp
  have e := congrArg (fun v : Int => v % p) (telescope F u (p^(d+1)))
  dsimp only at e
  have on (x : Nat) : F x % p = F x := by
    have := bits x
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [Int.add_emod,weight _ (by omega),on,Int.add_zero,on,
    Int.add_emod,weight _ (by omega),Int.zero_add,on,on,Nat.add_comm _ u] at e
  exact e.symm

private theorem reduced (pos : 0 < a)
    (step : ∀ u, u+a < N → F (u+a) = F u) (lt : i < N) : F i = F (i%a) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < a
    · rw [Nat.mod_eq_of_lt small]
    have sub := ih (i-a) (by omega) (by omega)
    rw [Nat.mod_eq_sub_mod (by omega : i ≥ a),←sub]
    have h := step (i-a) (by omega)
    rwa [Nat.sub_add_cancel (by omega : a ≤ i)] at h

private theorem conflict (pos : 0 < a) (room : 2 < b) (cop : Nat.gcd b a = 1)
    (left : ∀ u, u+a < a*b → F (u+a) = F u)
    (right : ∀ u, u+b < a*b → F (u+b) = F u) : F 0 = F 2 := by
  obtain ⟨k,lt,hit⟩ := solve (by omega) cop 0 room
  rw [Nat.zero_add] at hit
  have small := Nat.mul_lt_mul_of_pos_left lt pos
  have x := reduced pos left small
  have y := reduced (by omega) right small
  rw [Nat.mul_mod_right] at x
  rw [hit] at y
  exact x.symm.trans y

/-- Quantitative tradeoff for two padded digit encodings of any bit
table whose entries at indices zero and two differ. -/
theorem product_bound (bits : ∀ t, F t = 0 ∨ F t = 1) (different : F 0 ≠ F 2)
    (binary : Computes 2 d N F) (ternary : Computes 3 e N F) :
    N < 2^(5*((d+1)*(e+1))) := by
  apply Nat.lt_of_not_le
  intro enough
  let P := (d+1)*(e+1)
  let B := 2^(d+1)
  let C := 3^(e+1)
  have pos : 0 < B := Nat.two_pow_pos _
  have room : 2 < C :=
    Nat.lt_of_lt_of_le (by decide : 2 < 3^1) (Nat.pow_le_pow_right (by decide) (by omega))
  have cop : Nat.gcd C B = 1 :=
    Nat.gcd_pow_left_of_gcd_eq_one (Nat.gcd_pow_right_of_gcd_eq_one (by decide))
  have widthB : B ≤ 3^(d+1) := Nat.pow_le_pow_left (by decide) _
  have widthC : C ≤ 2^(2*(e+1)) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have p1 : e+1 ≤ P := Nat.le_mul_of_pos_left _ (by omega)
  have p2 : d+1 ≤ P := Nat.le_mul_of_pos_right _ (by omega)
  apply different
  apply conflict pos room cop
  · intro u low
    have limit : 3^((d+1+(e+1))+(d+1)*(2*e+1)) ≤ N := by
      calc
        _ ≤ 3^(3*P) := by
          apply Nat.pow_le_pow_right (by decide)
          rw [Nat.mul_add,Nat.mul_one, Nat.mul_left_comm (d+1) 2 e]
          unfold P at *
          simp only [Nat.mul_add,Nat.mul_one] at *
          omega
        _ ≤ 2^(5*P) := by
          rw [Nat.pow_mul,Nat.pow_mul 2]
          exact Nat.pow_le_pow_left (by decide) _
        _ ≤ N := enough
    apply period (by decide) (by decide) (by decide) bits binary ternary widthB limit
    rw [Nat.pow_add 3 (d+1) (e+1)]
    exact Nat.lt_of_lt_of_le low (Nat.mul_le_mul_right C widthB)
  · intro u low
    have limit : 2^((d+1+2*(e+1))+2*(e+1)*(2*d+1)) ≤ N := by
      apply Nat.le_trans _ enough
      apply Nat.pow_le_pow_right (by decide)
      have same : 2*(e+1)*(2*d) = 4*(d*(e+1)) := by
        rw [show 4=2*2 by decide]
        ac_rfl
      rw [Nat.mul_add (2*(e+1)),Nat.mul_one,same]
      unfold P at p2
      rw [Nat.succ_mul d (e+1)] at p2 ⊢
      omega
    apply period (by decide) (by decide) (by decide) bits ternary binary widthC limit
    rw [Nat.pow_add 2 (d+1) (2*(e+1))]
    exact Nat.lt_of_lt_of_le low (Nat.mul_le_mul_left B widthC)

def center (t : Nat) : Int := (run Counter.one t 0).toNat

/-- A direct bound on the actual Rule 30 center, including tick zero. -/
theorem center_bound (binary : Computes 2 d N center) (ternary : Computes 3 e N center) :
    N < 2^(5*((d+1)*(e+1))) := by
  apply product_bound _ _ binary ternary
  · intro t
    unfold center
    cases run Counter.one t 0 <;> decide
  · decide

end Rule30.PrizeRadix
