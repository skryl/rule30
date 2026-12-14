import Rule30.TransitSpace

/-!
Degrees with respect to the binary time difference. The difference
of order 2^h compares samples that many ticks apart. Taking the OR
of two time series adds their degree bounds and preserves a common
dyadic period.
-/
namespace Rule30.Transit.Time

abbrev Line := Nat → Bool

def change (f : Line) : Line := fun t => f (t+1) ^^ f t

def diff (f : Line) : Nat → Line
  | 0 => f
  | j+1 => change (diff f j)

def Degree (f : Line) (n : Nat) := ∀ t, diff f (n+1) t = false

def Repeat (f : Line) (p : Nat) := ∀ t, f (t+p) = f t

def next (f : Line) : Line := fun t => f (t+1)
def neg (f : Line) : Line := fun t => !f t
def sum (f g : Line) : Line := fun t => f t ^^ g t
def prod (f g : Line) : Line := fun t => f t && g t
def join (f g : Line) : Line := fun t => f t || g t

variable {f g : Line} {n m : Nat}

theorem diff_add (f : Line) (n m : Nat) :
    diff f (n+m) = diff (diff f n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc,diff,diff,ih]

theorem diff_one (f : Line) (n : Nat) : diff f (n+1) = diff (change f) n := by
  rw [Nat.add_comm,diff_add];rfl

theorem diff_next (f : Line) (n : Nat) (t : Nat) :
    diff (next f) n t = diff f n (t+1) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [diff,diff]
    unfold change
    rw [ih,ih]

theorem diff_sum (f g : Line) (n : Nat) (t : Nat) :
    diff (sum f g) n t = (diff f n t ^^ diff g n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [diff,diff,diff]
    unfold change
    rw [ih,ih]
    exact (show ∀ a b c d : Bool,
      ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _

theorem frobenius (h : Nat) (f : Line) (t : Nat) :
    diff f (2^h) t = (f (t+2^h) ^^ f t) := by
  induction h generalizing f t with
  | zero => rfl
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_two,diff_add,ih,ih,ih,Nat.add_assoc]
    exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) by decide) _ _ _

theorem Degree.mono (a : Degree f n) (h : n ≤ m) : Degree f m := by
  induction h with
  | refl => exact a
  | step _ ih =>
    intro t
    rw [diff]
    unfold change
    rw [ih,ih]
    rfl

theorem Degree.neg (a : Degree f n) : Degree (neg f) n := by
  have eq : change (Time.neg f) = change f := by
    funext i
    unfold change Time.neg
    cases f (i+1) <;> cases f i <;> rfl
  intro t
  rw [diff_one,eq,← diff_one]
  exact a t

theorem Degree.add (a : Degree f n) (b : Degree g n) : Degree (sum f g) n := by
  intro t
  rw [diff_sum,a t,b t];rfl

theorem Degree.next (a : Degree f n) : Degree (next f) n := by
  intro t
  rw [diff_next,a (t+1)]

theorem Degree.down (a : Degree f (n+1)) : Degree (change f) n := by
  intro t
  rw [← diff_one]
  exact a t

theorem Degree.up (a : Degree (change f) n) : Degree f (n+1) := by
  intro t
  rw [diff_one]
  exact a t

theorem Degree.const (a : Degree f 0) (t : Nat) : change f t = false := a t

theorem Degree.mul (a : Degree f n) (b : Degree g m) : Degree (prod f g) (n+m) := by
  suffices aux : ∀ k n m, n+m=k → ∀ f g, Degree f n → Degree g m → Degree (prod f g) (n+m) from
    aux _ n m rfl f g a b
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n m eqn f g a b
    have aux {r s : Nat} {x y : Line} (p : Degree x r) (q : Degree y s) (h : r+s < k) :
        Degree (prod x y) (r+s) := ih _ h _ _ rfl x y p q
    have eq : change (prod f g) = sum (prod (change f) (Time.next g)) (prod f (change g)) := by
      funext i
      unfold sum prod change Time.next
      exact (show ∀ a b c d : Bool,
        ((a && b) ^^ (c && d)) = (((a ^^ c) && b) ^^ (c && (b ^^ d))) by decide) _ _ _ _
    cases n with
    | zero =>
      have fix : change (prod f g) = prod f (change g) := by
        rw [eq]; funext i
        simp [sum,prod,a.const]
      cases m with
      | zero =>
        intro t
        change change (prod f g) t = false
        rw [fix];simp [prod,b.const]
      | succ m =>
        apply Degree.up
        rw [fix]
        exact aux a b.down (by omega)
    | succ n =>
      cases m with
      | zero =>
        have fix : change (prod f g) = prod (change f) (Time.next g) := by
          rw [eq];funext i
          simp [sum,prod,b.const]
        apply Degree.up
        rw [fix]
        exact aux a.down b.next (by omega)
      | succ m =>
        rw [Nat.succ_add]
        apply Degree.up
        rw [eq]
        have q := aux a b.down (by omega)
        rw [Nat.succ_add] at q
        exact (aux a.down b.next (by omega)).add q
theorem Degree.or (a : Degree f n) (b : Degree g m) : Degree (join f g) (n+m) := by
  have u : join f g = Time.neg (prod (Time.neg f) (Time.neg g)) := by
    funext i
    simp [join,Time.neg,prod]
  rw [u]
  exact (a.neg.mul b.neg).neg

theorem Degree.period {h : Nat} (a : Degree f n) (lt : n < 2^h) : Repeat f (2^h) := by
  intro t
  have z := a.mono (m:=2^h-1) (by omega) t
  rw [show 2^h-1+1=2^h by omega,frobenius] at z
  exact (show ∀ a b : Bool, (a ^^ b) = false → a=b by decide) _ _ z

theorem Repeat.cap {h : Nat} (a : Repeat f (2^h)) : Degree f (2^h-1) := by
  intro t
  have hp : 0 < 2^h := Nat.pow_pos (by decide)
  rw [show 2^h-1+1=2^h by omega,frobenius,a t,Bool.xor_self]

theorem Repeat.or (a : Repeat f n) (b : Repeat g n) : Repeat (join f g) n := by
  intro t
  unfold join
  rw [a t,b t]

end Rule30.Transit.Time
