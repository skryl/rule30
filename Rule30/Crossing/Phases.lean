import Rule30.MovingCounter
import Rule30.Front

/-!
The two sides have the same period-four background 1110. One initial
change, at site zero, activates an unbounded family of physical command
rewrites. A finite collection of suitably spaced commands can display
any requested binary vector in a common short interval. The choice of
when to observe is external. There is no intervention on the orbit.
-/
namespace Rule30.PhaseReader
open MovingCounter

/-- The site indexed by j is the physical site j+t at tick t. -/
def front (x : Row) (t : Nat) : Row := fun j => run x t (j+t)

def atSite (x : Row) (j : Int) : Row := fun i => x (j+i)

variable {x y : Row} {j : Int}

theorem shift (x : Row) (j : Int) (t : Nat) (i : Int) :
    run (atSite x j) t i = run x t (j+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run, step, ih]
    congr 2 <;> omega

private theorem zero (x : Row) : front x 0 = x := by
  funext i
  simp [front,run]

theorem combine (x : Row) (s t : Nat) : front x (s+t) = front (front x s) t := by
  funext i
  unfold front
  rw [run_add]
  have e : (fun j => run x s (j+↑s)) = atSite (run x s) s := by
    funext j
    simp [atSite, Int.add_comm]
  rw [e, shift]
  congr 1
  omega

theorem persistent (h : Rightmost x y j) (t : Nat) :
    Rightmost (front x t) (front y t) j := by
  have e := h.after t
  exact ⟨e.1,fun i hi => e.2 (i+t) (by omega)⟩

def bg := background true
def seed (b : Bool) : Row := fun i => if i = 0 then !b else bg i

theorem inactive : seed false = bg := by
  funext i
  by_cases h : i = 0
  · subst i; rfl
  simp [seed,h]

theorem active : Rightmost (seed true) bg 0 :=
  ⟨by decide, fun i hi => by simp [seed,show i ≠ 0 by omega]⟩

theorem outline : Prefix (seed true) true := by
  intro i hi
  simp only [seed,marker,bg,if_neg (show i ≠ 0 by omega)]
  split
  · rcases show i = -4 ∨ i = -3 ∨ i = -2 ∨ i = -1 by omega with h|h|h|h <;> rw [h] <;> rfl
  · rfl

theorem init : Register (seed true) false true := by
  constructor <;> rfl

private theorem repeat4 (t : Nat) (i : Int) : front bg t i = front bg t (i%4) := by
  unfold front
  have mod (z : Int) : run bg t z = run bg t (z%4) := by
    induction t generalizing z with
    | zero =>
      simp [run,bg,background]
    | succ t ih =>
      simp only [run,step]
      rw [ih (z-1),ih z,ih (z+1),ih (z%4-1),ih (z%4+1),
        show (z%4-1)%4=(z-1)%4 by omega,show (z%4+1)%4=(z+1)%4 by omega]
  rw [mod (i+t), mod (i%4+t), Int.emod_add_emod]

private theorem cycle : front bg 8 = bg := by
  funext i
  have tab (j : Fin 4) : front bg 8 j.val = bg j.val := by decide +revert +kernel
  let r : Fin 4 := ⟨(i%4).toNat,by omega⟩
  rw [repeat4,← show (r.val:Int)=i%4 by change (↑(i%4).toNat:Int)=i%4;omega,
      tab, show (r.val:Int)=i%4 by change (↑(i%4).toNat:Int)=i%4;omega]
  simp [bg,background]

theorem cycles (q : Nat) : front bg (8*q) = bg := by
  induction q with
  | zero => exact zero _
  | succ q ih => rw [Nat.mul_succ,combine,ih,cycle]

/-- The n-th clock interval uses the eight-tick period of the background. -/
def span (n : Nat) := 8 * 2^n

private theorem moving (q : Nat) :
    front (seed true) (4*q) (-6*q) = false := by
  have low := (orbit outline init q).2.low
  have value (k : Nat) : (iterate true (false,true) k).1 = false := by
    induction k with
    | zero => rfl
    | succ k ih => simp [iterate,act,ih]
  rw [value] at low
  unfold frame at low
  unfold front
  rw [show (-6:Int)*q+↑(4*q)=0-2*q by omega]
  exact low

private theorem differs (n : Nat) : ∃ i : Int, -(↑(12*2^n : Nat):Int) ≤ i ∧ i ≤ 0 ∧ Rightmost (front (seed true) (span n)) (seed true) i := by
  have right (i : Int) (hi : i > 0) :
      front (seed true) (span n) i = seed true i := by
    rw [(persistent active _).2 i hi, span, cycles, active.2 _ hi]
  let q := 2 * 2^n
  have pos : 0 < q := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have mismatch : front (seed true) (span n) (-6*q) ≠ seed true (-6*q) := by
    rw [show span n = 4*q by unfold span q; omega, moving]
    simp [seed, bg, background, show (-6:Int)*q ≠ 0 by omega,
      show (-6*(q:Int))%4 ≠ 3 by omega]
  have ne : front (seed true) (span n) ≠ seed true :=
    fun same => mismatch (congrFun same _)
  obtain ⟨i,h⟩ := exists_rightmost ne (r:=0) right
  exact ⟨i,Int.le_of_not_gt (fun l => mismatch (h.2 _ (by unfold q; omega))),
    Int.le_of_not_gt (fun pos => h.1 (right i pos)),h⟩

private def scan (n : Nat) : Nat → Int
  | 0 => 0
  | d+1 =>
    let j := scan n d
    if front (seed true) (span n) j = seed true j then -(↑(d+1):Int) else j

theorem scan_bound (n d : Nat) : -(d:Int) ≤ scan n d ∧ scan n d ≤ 0 := by
  induction d with
  | zero => simp [scan]
  | succ d ih => simp only [scan]; split <;> omega

private theorem found {n : Nat}
    (h : Rightmost (front (seed true) (span n)) (seed true) j) (d : Nat)
    (lo : -(d:Int) ≤ j) (hi : j ≤ 0) : scan n d = j := by
  induction d with
  | zero => simp [scan]; omega
  | succ d ih =>
    simp only [scan]
    by_cases e : -(d:Int) ≤ j
    · rw [ih e, if_neg h.1]
    · have b := scan_bound n d
      rw [if_pos (h.2 _ (by omega))]
      omega

/-- The rightmost site changed by the n-th clock pulse, found by
a finite scan starting at zero. -/
def site (n : Nat) := scan n (12*2^n)

theorem site_bounds (n : Nat) : -(↑(12*2^n : Nat):Int) ≤ site n ∧ site n ≤ 0 :=
  scan_bound _ _

theorem clock (n : Nat) :
    Rightmost (front (seed true) (span n)) (seed true) (site n) := by
  obtain ⟨i,lo,hi,h⟩ := differs n
  rw [site, found h _ lo hi]
  exact h

theorem single (n t : Nat) :
    Rightmost (front (seed true) (t+span n)) (front (seed true) t) (site n) := by
  rw [Nat.add_comm, combine]
  exact persistent (clock n) t

private theorem two (n t : Nat) (h : site n ≤ j) :
    front (seed true) (t+span (n+1)) j = front (seed true) t j := by
  rw [show span (n+1) = span n + span n by simp [span,Nat.pow_succ]; omega,
    ← Nat.add_assoc]
  rcases (show site n = j ∨ site n < j by omega) with eq|lt
  · subst j
    exact (show ∀ a b c : Bool, a ≠ b → b ≠ c → a = c by decide) _ _ _
      (single n (t+span n)).1 (single n t).1
  · exact ((single n (t+span n)).2 _ lt).trans ((single n t).2 _ lt)

theorem leftward (n : Nat) : site (n+1) < site n := by
  apply Int.lt_of_not_ge
  intro ge
  have eq := two n 0 ge
  rw [Nat.zero_add,zero] at eq
  exact (clock (n+1)).1 eq

theorem depth (n : Nat) : site n ≤ -(n:Int) := by
  induction n with
  | zero => exact (scan_bound _ _).2
  | succ n ih => have := leftward n; omega

private theorem times (b : Bool) (n t k : Nat) (h : site n ≤ j) :
    front (seed b) (t+span (n+1)*k) j = front (seed b) t j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    cases b with
    | true => exact (two n _ h).trans ih
    | false =>
      rw [inactive,Nat.add_comm _ (span (n+1)),combine,show span (n+1)=8*2^(n+1) by rfl,cycles]
      rw [inactive] at ih
      exact ih

theorem toggle (b : Bool) (n t : Nat) (h : site n ≤ j) :
    front (seed b) (t+span n) j =
      (front (seed b) t j ^^ (b && decide (j = site n))) := by
  cases b with
  | false => rw [inactive,Nat.add_comm,combine,span,cycles]; simp
  | true =>
    rcases (show site n = j ∨ site n < j by omega) with eq|lt
    · subst j
      simp only [decide_true,Bool.true_and,Bool.xor_true]
      exact (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ (single n t).1
    · simp [Int.ne_of_gt lt,(single n t).2 _ lt]

/-- Extra ticks before the eleven cells align as C01110 followed by
11101. This phase is at most six. -/
def phase (j : Int) : Nat := 2*((j-2)%4).toNat

theorem phase_le (j : Int) : phase j ≤ 6 := by unfold phase; omega

theorem template (j : Int) (i : Nat) (hi : i ≤ 10) :
    front bg (phase j) (j+i) = decide (i%4 ≠ 1) := by
  have table (r : Fin 4) (s : Fin 11) :
      front bg (phase r.val) (↑r.val+↑s.val) = decide (s.val%4 ≠ 1) := by
    decide +revert +kernel
  let r : Fin 4 := ⟨(j%4).toNat,by omega⟩
  have e : (r.val:Int)=j%4 := by change (↑(j%4).toNat:Int)=j%4; omega
  have p : phase j = phase r.val := by unfold phase; omega
  have a := table r ⟨i,by omega⟩
  rw [repeat4] at a
  rw [repeat4,p,show (j+↑i)%4=((r.val:Int)+i)%4 by omega]
  exact a

private theorem untouched (b : Bool) (i t : Nat) (hi : i ≤ 10)
    (period : 8 ∣ t) (far : j+2*t+22 < 0) :
    front (seed b) (t+phase j) (j+i) = decide (i%4 ≠ 1) := by
  have eq : front (seed b) (t+phase j) (j+i) = front bg (t+phase j) (j+i) := by
    apply light_cone
    intro k _ hk
    have := phase_le j
    simp [seed,show k ≠ 0 by omega]
  obtain ⟨u,rfl⟩ := period
  rw [eq,combine,cycles,template _ _ hi]

/-- Eleven sites beginning at j form one genuine instruction and its
two input cells, with all separator cells in the prescribed positions. -/
def Pattern (x : Row) (j : Int) (c : Bool) :=
  ∀ i : Nat, i ≤ 10 → x (j+i) = if i = 0 then c else decide (i%4 ≠ 1)

theorem Pattern.decode {c : Bool} (h : Pattern x j c) :
    Command (atSite x (j+6)) c ∧ Register (atSite x (j+6)) true true := by
  constructor <;> constructor
  all_goals unfold atSite
  all_goals
    first
    | rw [show j+6+(-6) = j+↑(0:Nat) by omega]; exact h 0 (by decide)
    | rw [show j+6+(-5) = j+↑(1:Nat) by omega]; exact h 1 (by decide)
    | rw [show j+6+(-4) = j+↑(2:Nat) by omega]; exact h 2 (by decide)
    | rw [show j+6+(-3) = j+↑(3:Nat) by omega]; exact h 3 (by decide)
    | rw [show j+6+(-2) = j+↑(4:Nat) by omega]; exact h 4 (by decide)
    | rw [show j+6+(-1) = j+↑(5:Nat) by omega]; exact h 5 (by decide)
    | rw [show j+6+0 = j+↑(6:Nat) by omega]; exact h 6 (by decide)
    | rw [show j+6+1 = j+↑(7:Nat) by omega]; exact h 7 (by decide)
    | rw [show j+6+2 = j+↑(8:Nat) by omega]; exact h 8 (by decide)
    | rw [show j+6+3 = j+↑(9:Nat) by omega]; exact h 9 (by decide)
    | rw [show j+6+4 = j+↑(10:Nat) by omega]; exact h 10 (by decide)

theorem Pattern.execute {c : Bool} (h : Pattern x j c) :
    Register (atSite (front x 4) j) c true := by
  obtain ⟨instruction,reg⟩ := h.decode
  have r := reg.act instruction
  have eq : turn (atSite x (j+6)) = atSite (front x 4) j := by
    funext i
    rw [turn,shift,atSite,front]
    congr 1
    omega
  rw [eq] at r
  simpa using r

def waitBit (n : Nat) (d : Bool) := if d then span n else 0

theorem aligned (b d : Bool) (n t copies : Nat)
    (period : 8 ∣ t) (far : site n + 2*t + 22 < 0) :
    Pattern (front (seed b) (t+waitBit n d+span (n+1)*copies+phase (site n)))
      (site n) (!(b && d)) := by
  intro i hi
  have before := untouched b i t hi period far
  rw [show t+waitBit n d+span (n+1)*copies+phase (site n) =
    t+phase (site n)+waitBit n d+span (n+1)*copies by omega, times _ _ _ _ (by omega)]
  cases d with
  | false =>
    simp only [waitBit, Bool.false_eq_true, if_false, Nat.add_zero,before]
    split <;> simp_all
  | true =>
    rw [show waitBit n true = span n by rfl, toggle _ _ _ (by omega),before]
    by_cases h : i = 0
    · subst i; simp
    · simp [h,show site n + (i:Int) ≠ site n by omega]

/-- Sufficient separation. A shorter clock can finish before a disturbance
travels to the next instruction. This deliberately conservative recurrence
grows extremely quickly. -/
def slot : Nat → Nat
  | 0 => 23
  | i+1 => slot i + 2*span (slot i) + 1

def dial (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => dial w n + waitBit (slot n) (w n)

def moment (w : Nat → Bool) (n copies : Nat) :=
  dial w n + span (slot n)*copies

def address (i : Nat) := site (slot i)

theorem slot_lt {i n : Nat} (hi : i < n) : slot i < slot n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [slot]
    by_cases h : i=n
    · subst i; omega
    have := ih (by omega)
    omega

theorem site_lt {i n : Nat} (hi : i < n) : site n < site i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := leftward n
    by_cases h : i=n
    · subst i; omega
    have := ih (by omega)
    omega

theorem distinct {i n : Nat} (hi : i < n) : address n < address i := site_lt (slot_lt hi)

private theorem wait_le (n : Nat) (b : Bool) : waitBit n b ≤ span n := by
  cases b <;> simp [waitBit]

private theorem room (w : Nat → Bool) (i : Nat) :
    site (slot i) + 2*↑(dial w i) + 22 < 0 := by
  have h (n : Nat) : 2*dial w n + 23 ≤ slot n := by
    induction n with
    | zero => simp [slot,dial]
    | succ n ih =>
      rw [slot,dial]
      have := wait_le (slot n) (w n)
      omega
  have := h i
  have := depth (slot i)
  omega

private theorem period (w : Nat → Bool) (i : Nat) : 8 ∣ dial w i := by
  induction i with
  | zero => simp [dial]
  | succ n ih =>
    rw [dial]
    refine Nat.dvd_add ih ?_
    cases w n <;> simp [waitBit,span,Nat.dvd_mul_right]

private theorem nested {i n : Nat} (hi : i < n) : span (slot i + 1) ∣ span (slot n) :=
  Nat.mul_dvd_mul_left 8 (Nat.pow_dvd_pow 2 (slot_lt hi))

private theorem split (w : Nat → Bool) (n i copies : Nat) (hi : i < n) :
    ∃ m, moment w n copies =
      dial w i + waitBit (slot i) (w i) + span (slot i + 1)*m := by
  have aux (k : Nat) (hk : i < k) :
      ∃ m, dial w k = dial w (i+1) + span (slot i + 1)*m := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases e : i=k
      · subst i; exact ⟨0, by simp⟩
      have before : i < k := by omega
      obtain ⟨m,u⟩ := ih before
      have more : span (slot i + 1) ∣ waitBit (slot k) (w k) := by
        cases w k with
        | false => simp [waitBit]
        | true => exact nested before
      obtain ⟨l,z⟩ := more
      refine ⟨m+l,?_⟩
      rw [dial,u,z,Nat.mul_add, Nat.add_assoc]
  obtain ⟨m,u⟩ := aux n hi
  obtain ⟨l,z⟩ := nested hi
  refine ⟨m+l*copies,?_⟩
  rw [moment,u,z,dial,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]

/-- Every finite control vector, on one fixed orbit. A common observation
time plus at most six additional ticks selects actual moving instructions.
With b=true, d=true chooses the command that flips the low register. -/
theorem commands (b : Bool) (w : Nat → Bool) (n i copies : Nat) (hi : i < n) :
    Pattern (front (seed b) (moment w n copies + phase (address i)))
      (address i) (!(b && w i)) := by
  obtain ⟨m,h⟩ := split w n i copies hi
  rw [h]
  exact aligned b (w i) (slot i) _ _ (period w i) (room w i)

/-- The first bit of the returned five-cell register is NAND of the
activation flag and the command selector. The high bit remains true. -/
theorem executed (b : Bool) (w : Nat → Bool) (n i copies : Nat) (hi : i < n) :
    Register (atSite (front (seed b) (moment w n copies + phase (address i) + 4))
      (address i)) (!(b && w i)) true := by
  rw [combine]
  exact (commands b w n i copies hi).execute

/-- At a single tick, without the per-instruction phase offset, the
chosen sites already show the arbitrary bits against the background. -/
theorem simultaneous (b : Bool) (w : Nat → Bool) (n i copies : Nat) (hi : i < n) :
    front (seed b) (moment w n copies) (address i) =
      (bg (address i) ^^ (b && w i)) := by
  have undisturbed : front (seed b) (dial w i) (site (slot i)) = bg (site (slot i)) := by
    have h : front (seed b) (dial w i) (site (slot i)) =
        front bg (dial w i) (site (slot i)) := by
      apply light_cone
      intro r _ upper
      have := room w i
      simp [seed,show r ≠ 0 by omega]
    rw [h]
    obtain ⟨s,e⟩ := period w i
    rw [e,cycles]
  obtain ⟨m,h⟩ := split w n i copies hi
  unfold address
  rw [h,times _ _ _ _ (Int.le_refl _)]
  cases w i with
  | false => simp [waitBit,undisturbed]
  | true =>
    rw [show waitBit (slot i) true = span (slot i) by rfl,
      toggle _ _ _ (Int.le_refl _),undisturbed]
    simp

theorem arbitrarily_late (w : Nat → Bool) (n t : Nat) :
    ∃ copies, t ≤ moment w n copies := by
  refine ⟨t,?_⟩
  have positive : 0 < span (slot n) := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have := Nat.le_mul_of_pos_left t positive
  unfold moment
  omega

/-- A counterfactual flip of just the returned low bit is still visible
as a command flip at any later valid instruction on that ray. -/
theorem flip_changes {k : Nat} {c : Bool} (h : Pattern (front x k) j c) :
    Pattern (front (edit x j (!x j)) k) j (!c) := by
  have ne : Rightmost (edit x j (!x j)) x j := by
    constructor
    · simp [edit]
    · intro u gt
      simp [edit, Int.ne_of_gt gt]
  have after := persistent ne k
  intro i hi
  by_cases e : i = 0
  · subst i
    have g := h 0 (by decide)
    simp only [Int.natCast_zero, Int.add_zero, if_true] at g ⊢
    rw [← g]
    exact (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ after.1
  · rw [after.2 _ (by omega), h i hi,if_neg e,if_neg e]

/-- A computed output becomes the mode cell of a subsequent operation.
The unedited orbit executes that operation. Flipping the earlier output
alone complements the next mode and therefore also its low output. -/
theorem feedback (b : Bool) (w : Nat → Bool) (n i copies : Nat) (hi : i < n) :
    let j := address i
    let c := !(b && w i)
    let out := front (seed b) (moment w n copies + phase j + 4)
    let wait := span (slot n)-4
    out j = c ∧ Pattern (front out wait) j c ∧
      Pattern (front (edit out j (!out j)) wait) j (!c) ∧
      Register (atSite (front out (wait+4)) j) c true ∧
      Register (atSite (front (edit out j (!out j)) (wait+4)) j) (!c) true := by
  intro j c out wait
  have low : out j = c := by
    have q := (executed b w n i copies hi).low
    simpa [atSite,j,c,out] using q
  have normal : Pattern (front out wait) j c := by
    have big : 4 ≤ span (slot n) := by
      unfold span
      have := Nat.two_pow_pos (slot n)
      omega
    unfold out
    rw [← combine,show moment w n copies + phase j + 4 + wait =
        moment w n (copies+1) + phase j by
        unfold moment wait
        rw [Nat.mul_succ]
        omega]
    exact commands b w n i _ hi
  have flipped := flip_changes normal
  exact ⟨low,normal,flipped,by rw [combine]; exact normal.execute,
    by rw [combine]; exact flipped.execute⟩

end Rule30.PhaseReader
