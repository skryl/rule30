import Rule30.PrizeAutomata
import Rule30.PrizeDiscrepancy

/-!
Binary index prediction at a moving clock and at the fixed center.
All machines read canonical binary inputs most significant bit first.

The i-th tap eventually complements after 2^i ticks. A collision of
prefixes at distance 2^d times an odd number, d ≤ i, persists when
appending i-d zeros. But then the two outputs are opposite. This gives
an exponential state lower bound in the tap number, even if correctness
is required only on a sufficiently late interval.

The path identity transfers the obstruction to a pair of predictors,
one for the center and one for the correction parity. The final results
show what an eventual center period would force on the parities alone.
No complexity lower bound for unrestricted algorithms is assumed.
-/
namespace Rule30.PrizeTap
open Counter PrizeAutomata Prize.Discrepancy

variable {n m i R p T : Nat}

/-- The machine may be wrong on an arbitrary finite initial segment. -/
def Predicts (M : Machine n) (f : Nat → Bool) :=
  ∃ T : Nat, ∀ t ≥ T, M.out (M.state t) = f t

private theorem odd_part (pos : 0 < p) : ∃ h z : Nat, p = (2*z+1)*2^h := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases odd : p%2 = 1
    · exact ⟨0,p/2,by simp; omega⟩
    obtain ⟨h,z,eq⟩ := ih (p/2) (by omega) (by omega)
    exact ⟨h+1,z,by rw [Nat.pow_succ, ← Nat.mul_assoc, ← eq]; omega⟩

private theorem align {a b : Nat} (lt : a < b) (small : b < 2^(i+1)) :
    ∃ k z : Nat, k ≤ i ∧ (b-a)*2^k = (2*z+1)*2^i := by
  obtain ⟨h,z,eq⟩ := odd_part (by omega : 0 < b-a)
  have le : h ≤ i := by
    apply Classical.byContradiction
    intro large
    have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ h by omega)
    have lo := Nat.mul_le_mul_right (2^h) (show 1 ≤ 2*z+1 by omega)
    rw [Nat.one_mul] at lo
    omega
  exact ⟨i-h,z, by omega, by rw [eq, Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le le]⟩

private def Doubles (q : Nat → Fin n) :=
  ∀ a b, 0 < a → 0 < b → q a = q b → q (2*a) = q (2*b)

private theorem append (M : Machine n) {t : Nat} (pos : 0 < t) (b : Bool) :
    M.state (2*t+b.toNat) = M.step (M.state t) b := by
  have := b.toNat_le
  rw [Machine.state, dif_neg (by omega), show (2*t+b.toNat)/2 = t by omega]
  cases b <;> simp

private theorem doubles (M : Machine n) : Doubles M.state := by
  intro a b ha hb eq
  simpa [eq] using (append M ha false).trans
    ((congrArg (fun q => M.step q false) eq).trans (append M hb false).symm)

private theorem zeros {q : Nat → Fin n} (d : Doubles q)
    {a b : Nat} (ha : 0 < a) (hb : 0 < b) (eq : q a = q b) (k : Nat) :
    q (a*2^k) = q (b*2^k) := by
  induction k with
  | zero => simpa using eq
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_comm (b*_) 2]
    exact d _ _ (Nat.mul_pos ha (Nat.pow_pos (by decide)))
      (Nat.mul_pos hb (Nat.pow_pos (by decide))) ih

/-- Start at R+1 to avoid appending bits to the one-letter input 0.
The stride c will be 1 or the odd part of a proposed center period. -/
private theorem obstruction {q : Nat → Fin n} (d : Doubles q) (i R c : Nat)
    (pos : 0 < c)
    (apart : ∀ u ≥ R, ∀ z : Nat,
      u+c*((2*z+1)*2^i) ≤ (R+c*2^(i+1))*2^i →
      q u ≠ q (u+c*((2*z+1)*2^i))) :
    2^(i+1) ≤ n := by
  apply Classical.byContradiction
  intro few
  let x (a : Nat) := R+1+c*a
  obtain ⟨a,b,lt,le,eq⟩ := Cascade.duplicate n (fun a => (q (x a)).val) (fun _ => Fin.isLt _)
  obtain ⟨k,z,hk,dist⟩ := align lt (by omega : b < 2^(i+1))
  have shifted := zeros d (show 0 < x a by unfold x; omega)
    (show 0 < x b by unfold x; omega) (Fin.ext eq) k
  have offset : x b * 2^k = x a * 2^k + c*((2*z+1)*2^i) := by
    have gap : x b = x a + c*(b-a) := by
      unfold x
      rw [Nat.add_assoc (R+1) (c*a), ← Nat.mul_add, Nat.add_sub_of_le (by omega)]
    rw [gap, Nat.add_mul, Nat.mul_assoc, dist]
  rw [offset] at shifted
  have lower : R ≤ x a * 2^k := by
    have h := Nat.mul_le_mul_left (x a) (show 1 ≤ 2^k from Nat.pow_pos (by decide))
    rw [Nat.mul_one] at h
    unfold x at *
    omega
  have upper : x b ≤ R+c*2^(i+1) := by
    have h := Nat.mul_le_mul_left c (show b+1 ≤ 2^(i+1) by omega)
    rw [Nat.mul_succ] at h
    unfold x
    omega
  apply apart _ lower z _ shifted
  rw [← offset]
  exact Nat.mul_le_mul upper (Nat.pow_le_pow_right (by decide) hk)

private theorem odd_flip {f : Nat → Bool} {lag : Nat}
    (flip : ∀ t ≥ R, f (t+lag) = !f t) (t : Nat) (late : R ≤ t) (z : Nat) :
    f (t+(2*z+1)*lag) = !f t := by
  induction z with
  | zero => simpa using flip t late
  | succ z ih =>
    have h := Nat.le_trans late (Nat.le_add_right t ((2*z+1)*lag))
    rw [show 2*(z+1)+1 = (2*z+1)+1+1 by omega, Nat.succ_mul, Nat.succ_mul,
      ← Nat.add_assoc, ← Nat.add_assoc, flip _ (Nat.le_trans h (Nat.le_add_right _ _)),
      flip _ h, ih]
    simp

private theorem readout_bound {f : Nat → Bool} {c : Nat} (M : Machine n)
    (out : Fin n → Bool) (pos : 0 < c)
    (flip : ∀ t ≥ R, f (t+c*2^i) = !f t)
    (correct : ∀ t ≥ R, t ≤ (R+c*2^(i+1))*2^i → out (M.state t) = f t) :
    2^(i+1) ≤ n := by
  apply obstruction (doubles M) i R c pos
  intro t ht z le eq
  have same := congrArg out eq
  rw [correct _ ht (by omega), correct _ (by omega) le, Nat.mul_left_comm c,
      odd_flip flip t ht z] at same
  exact Bool.not_eq_self _ |>.mp same.symm

/-- The dyadic part of any flip lag gives a state lower bound.
A finite interval suffices. -/
theorem stride_bound {f : Nat → Bool} {c : Nat} (M : Machine n) (pos : 0 < c)
    (flip : ∀ t ≥ R, f (t+c*2^i) = !f t)
    (correct : ∀ t ≥ R, t ≤ (R+c*2^(i+1))*2^i → M.out (M.state t) = f t) :
    2^(i+1) ≤ n :=
  readout_bound M M.out pos flip correct

/-- At a power-of-two lag, at least twice the lag in states is necessary. -/
theorem flip_bound {f : Nat → Bool} (M : Machine n)
    (flip : ∀ t ≥ R, f (t+2^i) = !f t)
    (correct : ∀ t ≥ R, t ≤ (R+2^(i+1))*2^i → M.out (M.state t) = f t) :
    2^(i+1) ≤ n := by
  apply stride_bound (i := i) (R := R) (c := 1) (f := f) M (by decide)
  · simpa using flip
  · simpa using correct

/-- The requested bit is a single moving tap of the single-cell seed,
at physical coordinate tap i - t. This is not a fixed center column. -/
theorem tap_bound (i : Nat) (M : Machine n)
    (correct : ∀ t ≥ ready i, t ≤ (ready i+2^(i+1))*2^i →
      M.out (M.state t) = read t (tap i)) :
    2^(i+1) ≤ n :=
  flip_bound (f := fun t => read t (tap i)) M (flip i) correct

private def pair (a : Fin m) (b : Fin n) : Fin (m*n) :=
  ⟨a.val + m*b.val, by
    have lt := Nat.mul_le_mul_left m b.isLt
    rw [Nat.mul_succ] at lt
    omega⟩

private theorem unpair {a c : Fin m} {b d : Fin n} (eq : pair a b = pair c d) :
    a = c ∧ b = d := by
  have pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have lo := congrArg (fun v => v.val % m) eq
  have hi := congrArg (fun v => v.val / m) eq
  simp only [pair, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt,
    Nat.mod_eq_of_lt c.isLt] at lo
  simp only [pair, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt a.isLt,
    Nat.div_eq_of_lt c.isLt, Nat.zero_add] at hi
  exact ⟨Fin.ext lo,Fin.ext hi⟩

private theorem joint_flip (i T : Nat) (C : Machine m) (P : Machine n)
    (left : Fin m → Bool) (right : Fin n → Bool)
    (opposite : ∀ t ≥ T,
      (left (C.state (t+2^i)) ^^ right (P.state (t+2^i))) =
      !(left (C.state t) ^^ right (P.state t))) :
    2^(i+1) ≤ m*n := by
  let q t := pair (C.state t) (P.state t)
  have d : Doubles q := by
    intro u v hu hv h
    obtain ⟨l,r⟩ := unpair h
    unfold q
    rw [doubles C u v hu hv l, doubles P u v hu hv r]
  apply obstruction d i T 1 (by decide)
  intro t ht z _ same
  rw [Nat.one_mul] at same
  obtain ⟨l,r⟩ := unpair same
  have off := odd_flip (f := fun t => left (C.state t) ^^ right (P.state t)) opposite t ht z
  rw [← l, ← r] at off
  exact Bool.not_eq_self _ |>.mp off.symm

private theorem joint (i a T : Nat) (C : Machine m) (P : Machine n)
    (left : Fin m → Bool) (right : Fin n → Bool)
    (eq : ∀ t ≥ T, (left (C.state t) ^^ right (P.state t)) = read (a+t) (tap i)) :
    2^(i+1) ≤ m*n := by
  apply joint_flip i (T+ready i) C P left right
  intro u late
  have := Nat.le_add_right u (2^i)
  rw [eq _ (by omega), eq _ (by omega), ← Nat.add_assoc, flip i _ (by omega)]

/-- Both machines receive j. They predict the center at tick tap i + 2j
and the corresponding path parity, respectively. -/
theorem affine_product {C : Machine m} {P : Machine n}
    (c : Predicts C (fun j => run one (tap i+2*j) 0))
    (p : Predicts P (parity (tap i))) : 2^(i+1) ≤ m*n := by
  obtain ⟨s,cs⟩ := c
  obtain ⟨t,pt⟩ := p
  dsimp only at cs
  apply joint i (tap i) (s+t) C P C.out P.out
  intro j late
  rw [cs j (by omega), pt j (by omega), ← center, anchored]
  simp [Bool.xor_assoc]

/-- The correction machine receives the physical tick, with no
constraint on ticks of the opposite parity. -/
def PhysicalParity (P : Machine n) (i : Nat) :=
  ∃ T : Nat, ∀ j ≥ T, P.out (P.state (tap i+2*j)) = parity (tap i) j

private def lastBit (r : Nat) := decide (r%2 = 1)

private theorem digit (r : Nat) : (lastBit r).toNat = r%2 := by
  by_cases h : r%2 = 1
  · simp [lastBit,h]
  · simp [lastBit,h,show r%2=0 by omega]

private theorem synchronize {P : Machine n} (p : PhysicalParity P i) {b : Bool}
    (hb : b.toNat = tap i%2) :
    ∃ T : Nat, ∀ u ≥ T, (run one (2*u+b.toNat) 0 ^^ P.out (P.step (P.state u) b)) =
      read (tap i-tap i/2+u) (tap i) := by
  obtain ⟨t,pt⟩ := p
  refine ⟨t+tap i+1, ?_⟩
  intro u late
  let j := u-tap i/2
  have time : 2*u+b.toNat = tap i+2*j := by unfold j; omega
  rw [← append P (by omega : 0 < u), time, pt j (by unfold j; omega), ← center, anchored,
    show tap i-tap i/2+u = tap i+j by unfold j; omega]
  simp [Bool.xor_assoc]

/-- Here C receives the actual tick t and predicts the entire center.
P also receives t, and is tested only on t = tap i + 2j. -/
theorem physical_product {C : Machine m} {P : Machine n}
    (c : Predicts C (fun t => run one t 0)) (p : PhysicalParity P i) :
    2^(i+1) ≤ m*n := by
  obtain ⟨s,cs⟩ := c
  obtain ⟨t,pt⟩ := synchronize p (digit (tap i))
  dsimp only at cs
  let b := lastBit (tap i)
  apply joint i (tap i-tap i/2) (s+t+1) C P
    (fun q => C.out (C.step q b)) (fun q => P.out (P.step q b))
  intro u late
  rw [← append C (by omega : 0 < u), cs _ (by omega)]
  exact pt u (by omega)

/-- An unconditional obstruction for two correction streams on the
same parity class of physical ticks. Their common center cancels. -/
theorem two_corrections {k : Nat} {A : Machine m} {B : Machine n}
    (lt : k < i) (same : tap k % 2 = tap i % 2)
    (a : PhysicalParity A k) (b : PhysicalParity B i) : 2^(i+1) ≤ m*n := by
  let d := lastBit (tap k)
  obtain ⟨s,as⟩ := synchronize a (digit (tap k))
  obtain ⟨t,bt⟩ := synchronize b ((digit (tap k)).trans same)
  apply joint_flip i (s+t+ready i) A B
    (fun q => A.out (A.step q d)) (fun q => B.out (B.step q d))
  intro u late
  have := Nat.le_add_right u (2^i)
  have l := as (u+2^i) (by omega)
  have r := bt (u+2^i) (by omega)
  rw [← Nat.add_assoc, preserve lt (by omega), ← as u (by omega)] at l
  rw [← Nat.add_assoc, flip i _ (by omega), ← bt u (by omega)] at r
  exact (show ∀ x y a b c d : Bool, (x ^^ a) = (y ^^ b) → (x ^^ c) = !(y ^^ d) →
    (a ^^ c) = !(b ^^ d) by decide) _ _ _ _ _ _ l r

private theorem multiple (rep : Center.Repeats one 0 T p) {t : Nat}
    (late : T ≤ t) (k : Nat) : run one (t+p*k) 0 = run one t 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, rep _ (Nat.le_trans late (Nat.le_add_right _ _)), ih]

/-- Write the proposed period as odd part c times 2^h. Whenever h ≤ i+1,
the center repeats after 2 c 2^i ticks but the tap flips after c 2^i.
Thus the correction must flip at this latter lag in j. -/
theorem parity_flip {h z : Nat}
    (rep : Center.Repeats one 0 T ((2*z+1)*2^h)) (hi : h ≤ i+1)
    (j : Nat) (late : T+ready i ≤ j) :
    parity (tap i) (j+(2*z+1)*2^i) = !parity (tap i) j := by
  have shift : tap i+2*(j+(2*z+1)*2^i) =
      tap i+2*j+(2*z+1)*2^h*2^(i+1-h) := by
    rw [Nat.mul_add, Nat.mul_assoc (2*z+1) (2^h), ← Nat.pow_add, Nat.add_sub_of_le hi,
      Nat.pow_succ]
    ac_rfl
  have eq := multiple rep (show T ≤ tap i+2*j by omega) (2^(i+1-h))
  have change := odd_flip (f := fun t => read t (tap i)) (flip i) (tap i+j) (by omega) z
  rw [← shift, ← center, ← center, anchored, anchored, ← Nat.add_assoc, change] at eq
  exact (show ∀ a b c : Bool, ((!a) ^^ b) = (a ^^ c) → b = !c by decide) _ _ _ eq

/-- Under a center period, the full exponential bound transfers to
a correction predictor reading j alone, even with an arbitrary warmup. -/
theorem parity_bound {h z : Nat} {P : Machine n}
    (rep : Center.Repeats one 0 T ((2*z+1)*2^h)) (hi : h ≤ i+1)
    (predicts : Predicts P (parity (tap i))) : 2^(i+1) ≤ n := by
  obtain ⟨s,correct⟩ := predicts
  apply stride_bound (f := parity (tap i)) (R := T+ready i+s)
    (i := i) (c := 2*z+1) P (by omega)
  · exact fun j late => parity_flip rep hi j (by omega)
  · exact fun j late _ => correct j (by omega)

/-- The same lower bound holds when the correction predictor receives
the physical endpoint tick. Only the required parity class is queried. -/
theorem physical_parity_bound {h z : Nat} {P : Machine n}
    (rep : Center.Repeats one 0 T ((2*z+1)*2^h)) (hi : h ≤ i+1)
    (predicts : PhysicalParity P i) : 2^(i+1) ≤ n := by
  obtain ⟨s,correct⟩ := predicts
  let r := tap i
  let b := lastBit r
  have bit : b.toNat = r%2 := digit r
  apply readout_bound (f := fun u => parity (tap i) (u-r/2))
    (R := T+ready i+s+r+1) (i := i) (c := 2*z+1)
    P (fun q => P.out (P.step q b)) (by omega)
  · intro u late
    rw [show u+(2*z+1)*2^i-r/2 = u-r/2+(2*z+1)*2^i by omega]
    exact parity_flip rep hi _ (by omega)
  · intro u late _
    rw [← append P (by omega : 0 < u), show 2*u+b.toNat = tap i+2*(u-r/2) by
      change 2*u+b.toNat = r+2*(u-r/2)
      omega]
    exact correct _ (by omega)

/-- A sufficient condition for aperiodicity. It suffices to beat
the tap's state cost at arbitrarily high individual taps. The predictor
and the length of its warmup may depend on the tap. -/
theorem parity_criterion
    (cheap : ∀ h : Nat, ∃ i ≥ h, ∃ n < 2^(i+1), ∃ P : Machine n,
      Predicts P (parity (tap i)) ∨ PhysicalParity P i) :
    ¬ ∃ T p, 0 < p ∧ Center.Repeats one 0 T p := by
  rintro ⟨T,p,hp,rep⟩
  obtain ⟨h,z,rfl⟩ := odd_part hp
  obtain ⟨i,hi,n,small,P,ok⟩ := cheap h
  apply Nat.not_le_of_lt small
  rcases ok with ok|ok
  · exact parity_bound rep (by omega) ok
  · exact physical_parity_bound rep (by omega) ok

/-- No machine hypothesis is needed if one can show the required flips
fail arbitrarily late. Only one sufficiently high tap per odd part
and proposed dyadic exponent is needed. -/
theorem missed_flips
    (miss : ∀ z h : Nat, ∃ i ≥ h, ∀ N : Nat, ∃ j ≥ N,
      parity (tap i) (j+(2*z+1)*2^i) = parity (tap i) j) :
    ¬ ∃ T p, 0 < p ∧ Center.Repeats one 0 T p := by
  rintro ⟨T,p,hp,rep⟩
  obtain ⟨h,z,rfl⟩ := odd_part hp
  obtain ⟨i,hi,often⟩ := miss z h
  obtain ⟨j,late,eq⟩ := often (T+ready i)
  rw [parity_flip rep (by omega : h ≤ i+1) j late] at eq
  exact (Bool.not_eq_self _).mp eq

end Rule30.PrizeTap
