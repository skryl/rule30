import Rule30.Clock

/-!
A return map acting on circular words of arbitrary positive length.
In the left-moving frame take a column identically zero followed by a
p-periodic column w. March toward the right until the next zero. The
word immediately before that zero is a permutation of w on the set of
p-bit words. Its parity determines whether the next column complements
after p ticks, in the actual Rule 30 orbit with no further initialization.
-/
namespace Rule30.ZeroReturn
open Carrier

structure Word (p : Nat) where
  bit : Nat → Bool
  period : ∀ t, bit (t+p) = bit t

variable {p n : Nat}

def nil (p : Nat) : Word p := ⟨fun _ => false, fun _ => rfl⟩

theorem Word.ext {a b : Word p} (h : ∀ t, a.bit t = b.bit t) : a = b := by
  cases a; cases b; simp only [Word.mk.injEq]; exact funext h

theorem Word.small (hp : 0 < p) {a b : Word p} (h : ∀ t < p, a.bit t = b.bit t) :
    a = b := by
  apply Word.ext
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h' : t < p
    · exact h t h'
    rw [show t = t-p+p by omega,a.period,b.period,ih (t-p) (by omega)]

theorem Word.high (hp : 0 < p) {b : Word p} (nz : b ≠ nil p) :
    ∃ t < p, b.bit t = true := by
  apply Classical.byContradiction
  intro no
  apply nz
  apply Word.small hp
  intro t ht
  exact Bool.eq_false_iff.mpr fun h => no ⟨t,ht,h⟩

/-- A circular word may be rotated without changing the space rule. -/
def Word.rotate (a : Word p) (d : Nat) : Word p :=
  ⟨fun t => a.bit (d+t), fun t => by dsimp; rw [← Nat.add_assoc, a.period]⟩

theorem Word.awake (hp : 0 < p) {b : Word p} (nz : b ≠ nil p) (s : Nat) :
    ∃ t, s ≤ t ∧ t < s+p ∧ b.bit t = true := by
  have ne : b.rotate s ≠ nil p := by
    intro eq
    obtain ⟨i,_,hi⟩ := Word.high hp nz
    have large : s ≤ i+s*p := by
      have := Nat.mul_le_mul_left s hp
      omega
    have rep (k : Nat) : b.bit (i+k*p) = true := by
      induction k with
      | zero => simpa using hi
      | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,b.period,ih]
    have bad := congrArg (fun a : Word p => a.bit (i+s*p-s)) eq
    change b.bit (s+(i+s*p-s)) = false at bad
    rw [show s+(i+s*p-s) = i+s*p by omega,rep] at bad
    contradiction
  obtain ⟨i,lt,hi⟩ := Word.high hp ne
  exact ⟨s+i,by omega,by omega,hi⟩

def Recurs (a b : Word p) (c : Nat → Bool) :=
  ∀ t, c (t+1) = localRule (a.bit t) (b.bit t) (c t)

def start (a b : Word p) : Nat → Bool
  | 0 => false
  | t+1 => localRule (a.bit t) (b.bit t) (start a b t)

private theorem settle (hp : 0 < p) {a b : Word p} (nz : b ≠ nil p)
    {c d : Nat → Bool} (hc : Recurs a b c) (hd : Recurs a b d)
    (t : Nat) (ht : p ≤ t) : c t = d t := by
  obtain ⟨i,lt,hi⟩ := Word.high hp nz
  have same (j : Nat) : c (i+1+j) = d (i+1+j) := by
    induction j with
    | zero => simp [hc i,hd i,hi,localRule]
    | succ j ih => rw [← Nat.add_assoc,hc,hd,ih]
  simpa [show i+1+(t-(i+1))=t by omega] using same (t-(i+1))

def solve (hp : 0 < p) (a b : Word p) (nz : b ≠ nil p) : Word p where
  bit t := start a b (t+p)
  period t := by
    have h : Recurs a b (fun i => start a b (i+p)) := by
      intro i
      dsimp
      rw [show i+1+p=i+p+1 by omega,start,a.period,b.period]
    exact settle hp nz h (fun _ => rfl) (t+p) (by omega)

theorem solve_recurs (hp : 0 < p) (a b : Word p) (nz : b ≠ nil p) :
    Recurs a b (solve hp a b nz).bit := by
  intro t
  simp only [solve,show t+1+p = t+p+1 by omega,start,a.period,b.period]

abbrev Pair (p : Nat) := Word p × Word p

theorem solve_unique (hp : 0 < p) {a b c : Word p} (nz : b ≠ nil p)
    (h : Recurs a b c.bit) : solve hp a b nz = c := by
  apply Word.ext
  intro t
  rw [← (solve hp a b nz).period t, ← c.period t]
  exact settle hp nz (solve_recurs hp _ _ nz) h _ (by omega)

/-- The value at the boundary is unused by the first return search. -/
noncomputable def go (hp : 0 < p) (q : Pair p) : Pair p := by
  classical
  exact if h : q.2 = nil p then q else (q.2,solve hp q.1 q.2 h)

def back (q : Pair p) : Pair p :=
  (⟨fun t => q.2.bit (t+1) ^^ (q.1.bit t || q.2.bit t),fun t => by
     dsimp; rw [q.1.period,q.2.period,show t+p+1=t+1+p by omega,q.2.period]⟩,q.1)

theorem undo (hp : 0 < p) (q : Pair p) (nz : q.2 ≠ nil p) :
    back (go hp q) = q := by
  rw [go,dif_neg nz]
  apply Prod.ext
  · apply Word.ext
    intro t
    change ((solve hp q.1 q.2 nz).bit (t+1) ^^
      (q.2.bit t || (solve hp q.1 q.2 nz).bit t)) = q.1.bit t
    rw [solve_recurs]
    simp [localRule,Bool.xor_assoc]
  · rfl

def iter {α : Type} (f : α → α) (x : α) : Nat → α
  | 0 => x
  | n+1 => f (iter f x n)

theorem iter_add {α : Type} (f : α → α) (x : α) (m n : Nat) :
    iter f x (m+n) = iter f (iter f x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

noncomputable def track (hp : 0 < p) (w : Word p) := iter (go hp) (nil p,w)

def clear (hp : 0 < p) (w : Word p) (d : Nat) :=
  ∀ i < d, (track hp w i).2 ≠ nil p

theorem first_ne {hp : 0 < p} {w : Word p} {d : Nat} (safe : clear hp w d)
    (pos : 0 < d) : (track hp w d).1 ≠ nil p := by
  cases d with
  | zero => omega
  | succ d =>
    have nz := safe d (by omega)
    rw [show track hp w (d+1) = go hp (track hp w d) by rfl,go,dif_neg nz]
    exact nz

theorem rollback {hp : 0 < p} {u v : Word p} {m k : Nat}
    (s : clear hp u m) (r : clear hp v (k+m))
    (eq : track hp u m = track hp v (k+m)) : k = 0 ∧ u = v := by
  induction m with
  | zero =>
    have h : k = 0 := by
      apply Classical.byContradiction
      intro ne
      exact first_ne r (by omega) (congrArg Prod.fst eq.symm)
    subst k
    exact ⟨rfl,congrArg Prod.snd eq⟩
  | succ m ih =>
    have lhs := s m (by omega)
    have rhs := r (k+m) (by omega)
    have h := congrArg back eq
    change back (go hp (track hp u m)) = back (go hp (track hp v (k+m))) at h
    rw [undo _ _ lhs,undo _ _ rhs] at h
    exact ih (fun i hi => s i (by omega)) (fun i hi => r i (by omega)) h

def key (q : Pair p) : Nat :=
  Plan.Packed.pack (fun t => if t < p then q.1.bit t else q.2.bit (t-p)) (2*p)

theorem key_inj (hp : 0 < p) {q r : Pair p} (eq : key q = key r) : q = r := by
  apply Prod.ext
  · apply Word.small hp
    intro t ht
    have h := congrArg (fun u => Nat.testBit u t) eq
    simpa [key,Plan.Packed.pack_bit,ht,show t<2*p by omega] using h
  · apply Word.small hp
    intro t ht
    have h := congrArg (fun u => Nat.testBit u (t+p)) eq
    simpa [key,Plan.Packed.pack_bit,show t+p<2*p by omega,show ¬ t+p < p by omega] using h

structure Ends (hp : 0 < p) (w : Word p) (d : Nat) : Prop where
  safe : clear hp w d
  stop : (track hp w d).2 = nil p
  small : d ≤ Clock.bound p

theorem terminate (hp : 0 < p) (w : Word p) : ∃ d, Ends hp w d := by
  have goal (n : Nat) (le : n ≤ Clock.bound p) :
      clear hp w n ∨ ∃ d, Ends hp w d := by
    induction n with
    | zero => exact Or.inl (fun i hi => by omega)
    | succ n ih =>
      rcases ih (by omega) with h|h
      · by_cases eq : (track hp w n).2 = nil p
        · exact Or.inr ⟨n,h,eq,by omega⟩
        exact Or.inl (by
          intro i hi
          by_cases same : i = n
          · rwa [same]
          exact h i (by omega))
      exact Or.inr h
  rcases goal _ (Nat.le_refl _) with h|h
  · obtain ⟨i,j,lt,le,eq⟩ := Cascade.duplicate (Clock.bound p) (fun n => key (track hp w n))
      (fun _ => Plan.Packed.pack_lt _ _)
    let k := j-i
    have e : j = k+i := by dsimp [k]; omega
    have same : track hp w i = track hp w (k+i) := by rw [← e]; exact key_inj hp eq
    have bad := rollback (fun a ha => h a (by omega)) (fun a ha => h a (by omega)) same
    dsimp [k] at bad
    omega
  exact h

noncomputable def distance (hp : 0 < p) (w : Word p) :=
  Classical.choose (terminate hp w)

theorem result (hp : 0 < p) (w : Word p) : Ends hp w (distance hp w) :=
  Classical.choose_spec (terminate hp w)

noncomputable def scatter (hp : 0 < p) (w : Word p) :=
  (track hp w (distance hp w)).1

theorem injective (hp : 0 < p) {u v : Word p} (eq : scatter hp u = scatter hp v) :
    u = v := by
  have same : track hp u (distance hp u) = track hp v (distance hp v) :=
    Prod.ext eq ((result hp u).stop.trans (result hp v).stop.symm)
  have aux {u v : Word p} (e : track hp u (distance hp u) = track hp v (distance hp v))
      (le : distance hp u ≤ distance hp v) : u = v := by
    let k := distance hp v - distance hp u
    have h : distance hp v = k+distance hp u := by dsimp [k];omega
    have r := (result hp v).safe
    rw [h] at r e
    exact (rollback (result hp u).safe r e).2
  exact (Nat.le_total (distance hp u) (distance hp v)).elim (aux same)
    (fun h => (aux same.symm h).symm)

theorem surjective (hp : 0 < p) (w : Word p) : ∃ u, scatter hp u = w := by
  obtain ⟨i,j,lt,_,eq⟩ := Cascade.duplicate (Clock.bound p)
    (fun n => key (nil p,iter (scatter hp) w n)) (fun _ => Plan.Packed.pack_lt _ _)
  have same : iter (scatter hp) w i = iter (scatter hp) w j := congrArg Prod.snd (key_inj hp eq)
  clear eq
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact ⟨_,same.symm⟩
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact ih j (by omega) (by omega) (injective hp same)


variable {x : Row} {i : Int} {s : Nat} {a b c : Word p}

/-- Actual column at physical site i−t from tick s onward. -/
def Phase (x : Row) (i : Int) (s : Nat) (a : Word p) :=
  ∀ t ≥ s, ray x t i = a.bit t

theorem Phase.later (h : Phase x i s a) {t : Nat} (ht : s ≤ t) : Phase x i t a :=
  fun _ hu => h _ (Nat.le_trans ht hu)

/-- The first one in b resets c. No initial value to its right is needed. -/
theorem Phase.next (hp : 0 < p) (ha : Phase x (i-1) s a) (hb : Phase x i s b)
    (nz : b ≠ nil p) (rule : Recurs a b c.bit) : Phase x (i+1) (s+p) c := by
  obtain ⟨j,lo,hi,on⟩ := Word.awake hp nz s
  have after (k : Nat) : ray x (j+1+k) (i+1) = c.bit (j+1+k) := by
    induction k with
    | zero =>
      rw [Nat.add_zero,advance,show i+1-2=i-1 by omega,Int.add_sub_cancel,
        ha j lo,hb j lo,rule,on]
      simp [localRule]
    | succ k ih =>
      rw [← Nat.add_assoc,advance,show i+1-2=i-1 by omega,Int.add_sub_cancel,
        ha _ (by omega),hb _ (by omega),rule,ih]
  intro t ht
  simpa [show j+1+(t-(j+1))=t by omega] using after (t-(j+1))

def At (x : Row) (i : Int) (s : Nat) (q : Pair p) :=
  Phase x (i-1) s q.1 ∧ Phase x i s q.2

theorem physical {hp : 0 < p} {w : Word p} (start : At x i s (nil p,w))
    (safe : clear hp w n) : At x (i+n) (s+n*p) (track hp w n) := by
  induction n with
  | zero => simpa [track,iter] using start
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun i hi => safe i (by omega))
    have nz := safe n (by omega)
    rw [show track hp w (n+1) = go hp (track hp w n) by rfl,go,dif_neg nz,
      Nat.succ_mul,← Nat.add_assoc,Int.natCast_succ,← Int.add_assoc]
    constructor
    · rw [Int.add_sub_cancel]
      exact b.later (Nat.le_add_right _ _)
    exact Phase.next hp a b nz (solve_recurs hp _ _ nz)

def integral (a : Word p) : Nat → Bool
  | 0 => false
  | t+1 => a.bit t ^^ integral a t

def parity (a : Word p) := integral a p

theorem integral_period (a : Word p) (t : Nat) :
    integral a (t+p) = (integral a t ^^ parity a) := by
  induction t with
  | zero => simp [integral,parity]
  | succ t ih =>
    rw [show t+1+p=t+p+1 by omega,integral,integral,a.period,ih,Bool.xor_assoc]

/-- Across a zero the next word is a prefix XOR with a single free phase. -/
theorem Phase.sum (ha : Phase x (i-1) s a) (hb : Phase x i s (nil p)) (t : Nat)
    (ht : s ≤ t) : ray x t (i+1) =
      (integral a t ^^ (integral a s ^^ ray x s (i+1))) := by
  have sol (k : Nat) : ray x (s+k) (i+1) =
      (integral a (s+k) ^^ (integral a s ^^ ray x s (i+1))) := by
    induction k with
    | zero => simp [← Bool.xor_assoc]
    | succ k ih =>
      rw [← Nat.add_assoc,advance,show i+1-2=i-1 by omega,Int.add_sub_cancel,
        ha _ (by omega),hb _ (by omega),ih,integral]
      simp [nil,localRule,Bool.xor_assoc]
  simpa [Nat.add_sub_of_le ht] using sol (t-s)

theorem Phase.shift (ha : Phase x (i-1) s a) (hb : Phase x i s (nil p))
    (t : Nat) (ht : s ≤ t) :
    ray x (t+p) (i+1) = (ray x t (i+1) ^^ parity a) := by
  rw [ha.sum hb _ (by omega),ha.sum hb _ ht,integral_period]
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

/-- One exact event. Its width, duration bound, output word, zero separator
and the conditional period doubling all refer to the same Rule 30 orbit. -/
theorem event (hp : 0 < p) (w : Word p) (start : At x i s (nil p,w)) :
    let d := distance hp w
    let j := i+d
    let k := s+d*p
    d ≤ 2^(2*p) ∧ At x j k (scatter hp w,nil p) ∧
    (∀ r < d, ∀ t ≥ k, ∃ u, t ≤ u ∧ u < t+p ∧ ray x u (i+r) = true) ∧
    (∀ t ≥ k, ray x (t+p) (j+1) = (ray x t (j+1) ^^ parity (scatter hp w))) := by
  have atEnd := physical start (result hp w).safe
  have fin : At x (i+distance hp w) (s+distance hp w*p) (scatter hp w,nil p) := by
    exact ⟨atEnd.1,by rw [← (result hp w).stop]; exact atEnd.2⟩
  refine ⟨(result hp w).small,fin,?_,fin.1.shift fin.2⟩
  intro r hr t ht
  obtain ⟨u,lo,hi,on⟩ := Word.awake hp ((result hp w).safe _ hr) t
  have phase := physical (hp := hp) (n := r) start
    (fun i h => (result hp w).safe _ (by omega))
  have le := Nat.mul_le_mul_right p (Nat.le_of_lt hr)
  exact ⟨u,lo,hi,(phase.2 u (by omega)).trans on⟩


def size (a : Word p) := if parity a then p+p else p

def integrate (a : Word p) (phase : Bool) : Word (size a) where
  bit t := integral a t ^^ phase
  period t := by
    cases h : parity a <;> simp [size,h,← Nat.add_assoc,integral_period,Bool.xor_assoc]

structure State where
  site : Int
  tick : Nat
  width : Nat
  positive : 0 < width
  word : Word width

namespace State

def Ready (u : State) (x : Row) :=
  At x u.site u.tick (nil u.width,u.word)

noncomputable def len (u : State) := distance u.positive u.word
noncomputable def output (u : State) := scatter u.positive u.word

/-- The extra phase is sampled from the actual orbit at the next start.
It is not an external control, and the theorem never edits that orbit. -/
noncomputable def next (x : Row) (u : State) : State :=
  let j := u.site + u.len + 1
  let t := u.tick + u.len * u.width
  let a := u.output
  ⟨j,t,size a,by have := u.positive; unfold size; split <;> omega,
    integrate a (integral a t ^^ ray x t j)⟩

theorem Ready.next {u : State} (h : u.Ready x) : (u.next x).Ready x := by
  have tr := (event u.positive u.word h).2.1
  constructor
  · intro t ht
    simpa [State.next,nil,len] using tr.2 t ht
  · exact tr.1.sum tr.2

noncomputable def rounds (x : Row) (u : State) := iter (State.next x) u

theorem Ready.forever {u : State} (h : u.Ready x) (k : Nat) :
    (u.rounds x k).Ready x ∧
    u.site + k ≤ (u.rounds x k).site ∧
    (u.rounds x (k+1)).width =
      if parity (u.rounds x k).output then (u.rounds x k).width*2 else (u.rounds x k).width := by
  refine ⟨?_,?_,by simp [rounds,iter,State.next,size,Nat.mul_two]⟩
  · induction k with
    | zero => exact h
    | succ k ih => exact ih.next
  · induction k with
    | zero => simp [rounds,iter]
    | succ k ih =>
      change u.site + ↑(k+1) ≤ (u.rounds x k).site + ↑(u.rounds x k).len + 1
      omega

end State

/-- Any persistent disagreement against every positive translate by B
on the left. For a spatially periodic tail one comparison is enough. -/
def Defect (x : Row) (j : Int) (B : Nat) :=
  ∀ k : Nat, 0 < k → ∀ s, ∃ t ≥ s, ray x t j ≠ ray x t (j-↑(k*B))

theorem At.retreat {q : Pair p} (h : At x i s q) :
    At x (i-1) s (back q) := by
  refine ⟨?_,h.1⟩
  intro t ht
  change ray x t (i-1-1) = (q.2.bit (t+1) ^^ (q.1.bit t || q.2.bit t))
  rw [← h.2 _ (by omega),← h.1 _ ht,← h.2 _ ht,advance,show i-1-1=i-2 by omega]
  simp [localRule,Bool.xor_assoc]

theorem At.left {q : Pair p} (h : At x i s q) (d : Nat) :
    At x (i-d) s (iter back q d) := by
  induction d with
  | zero => simpa [iter] using h
  | succ d ih =>
    rw [show i-↑(d+1)=i-d-1 by omega]
    exact ih.retreat

/-- Even one bounded-period column pair arbitrarily far to the right
would recover the defect from a matching location strictly to its left. -/
theorem Defect.bound {j : Int} {B : Nat} {q : Pair p}
    (h : Defect x j B) (hp : 0 < p) (seen : At x i s q) :
    i < j + ↑(Clock.bound p * B) := by
  apply Int.lt_of_not_ge
  intro large
  obtain ⟨r,l,lt,le,eq⟩ := Cascade.duplicate (Clock.bound p)
    (fun k => key (iter back q (k*B))) (fun _ => Plan.Packed.pack_lt _ _)
  have same : iter back q (r*B) = iter back q (l*B) := key_inj hp eq
  let d := (i-j).toNat
  have le' := Nat.mul_le_mul_right B (Nat.le_trans (Nat.le_of_lt lt) le)
  have far : r*B ≤ d := by dsimp [d]; omega
  have equalAfter : iter back q d = iter back q (d+(l-r)*B) := by
    have e := congrArg (fun v => iter back v (d-r*B)) same
    have le'' := Nat.mul_le_mul_right B (Nat.le_of_lt lt)
    dsimp only at e
    rw [← iter_add,← iter_add,Nat.add_sub_of_le far,
      show l*B+(d-r*B)=d+(l-r)*B by rw [Nat.sub_mul];omega] at e
    exact e
  obtain ⟨t,ht,bad⟩ := h (l-r) (by omega) s
  have left := (seen.left d).2 t ht
  have right := (seen.left (d+(l-r)*B)).2 t ht
  rw [equalAfter,← right] at left
  exact bad (by simpa only [show i-↑d=j by dsimp [d];omega,
    show i-↑(d+(l-r)*B)=j-↑((l-r)*B) by dsimp [d];omega] using left)

/-- Along a defect path the words must eventually exceed every fixed
width. In particular parity must order a doubling infinitely often. -/
theorem State.Ready.grows {j : Int} {B : Nat} {u : State} (h : u.Ready x)
    (bad : Defect x j B) (m : Nat) :
    ∃ k, ∀ n ≥ k, m < (u.rounds x n).width := by
  refine ⟨(j-u.site).toNat + Clock.bound m * B,?_⟩
  intro n hn
  obtain ⟨seen,far,_⟩ := h.forever n
  have small := bad.bound (u.rounds x n).positive seen
  apply Nat.lt_of_not_ge
  intro le
  have lim : Clock.bound (u.rounds x n).width ≤ Clock.bound m :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have cmp := Nat.mul_le_mul_right B lim
  omega


theorem State.Ready.doubles {j : Int} {B : Nat} {u : State} (h : u.Ready x)
    (bad : Defect x j B) (k : Nat) :
    ∃ n ≥ k, parity (u.rounds x n).output = true ∧
      (u.rounds x (n+1)).width = 2 * (u.rounds x n).width := by
  apply Classical.byContradiction
  intro no
  have constant (d : Nat) : (u.rounds x (k+d)).width = (u.rounds x k).width := by
    induction d with
    | zero => rfl
    | succ d ih =>
      have step := (h.forever (k+d)).2.2
      rw [← Nat.add_assoc, step]
      split
      · rename_i odd
        rw [if_pos odd] at step
        exact False.elim (no ⟨k+d,by omega,odd,by rw [step,Nat.mul_comm]⟩)
      exact ih
  obtain ⟨l,high⟩ := h.grows bad (u.rounds x k).width
  have large := high (k+l) (by omega)
  rw [constant] at large
  omega
end Rule30.ZeroReturn
