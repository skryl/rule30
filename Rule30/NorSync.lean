import Rule30.NorRecall

/-!
A fixed increasing subsequence of the command addresses has a
common read clock. At scan n all n+1 addresses are read at once,
then read in the opposite phase four ticks later. The next
address receives both of its NOR writes immediately afterwards.
-/
namespace Rule30.NorStream
open Counter Pulse NorSweep BlockReturn

theorem divides {i k : Nat} (h : i ≤ k) : period i ∣ period k := by
  unfold period delay
  exact Nat.pow_dvd_pow _ (by omega)

/-- One fixed address sequence, independent of any desired capacity
or diagnostic choices. The indices grow very rapidly. -/
def pick : Nat → Nat
  | 0 => 0
  | k+1 => pick k + period (pick k)

theorem pick_step (k : Nat) : pick k < pick (k+1) := by
  rw [pick]
  have := period_pos (pick k)
  omega

theorem pick_lt {i k : Nat} (lt : i < k) : pick i < pick k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : i=k
    · rw [e];exact pick_step _
    exact Nat.lt_trans (ih (by omega)) (pick_step _)

theorem pick_le {i k : Nat} (le : i ≤ k) : pick i ≤ pick k := by
  rcases Nat.eq_or_lt_of_le le with e|lt
  · rw [e];exact Nat.le_refl _
  exact Nat.le_of_lt (pick_lt lt)

/-- The common read clock for slots 0 through n. -/
def scan (n : Nat) := epoch (pick (n+1))

theorem scan_next (n : Nat) :
    scan (n+1) = scan n + 16*period (pick (n+1)) := by
  unfold scan epoch
  rw [pick,Nat.mul_add]
  omega

theorem scan_lt {m n : Nat} (lt : m < n) : scan m < scan n := by
  have := pick_lt (Nat.add_lt_add_right lt 1)
  unfold scan epoch
  omega

/-- Every chosen slot is in the same read phase at every later
scan. Neither the slots nor the times depend on a,b. -/
theorem aligned {k n : Nat} (h : k ≤ n) :
    ∃ r > 0, scan n = epoch (pick k) + r*period (pick k) := by
  induction n with
  | zero =>
    have e : k=0 := by omega
    rw [e]
    refine ⟨16,by decide,?_⟩
    unfold scan epoch
    rw [show pick (0+1)=pick 0+period (pick 0) by rfl,Nat.mul_add]
    omega
  | succ n ih =>
    by_cases e : k=n+1
    · rw [e,scan_next]
      exact ⟨16,by decide,rfl⟩
    obtain ⟨r,pos,eq⟩ := ih (by omega)
    obtain ⟨s,mul⟩ := divides (pick_le h)
    refine ⟨r+16*s,by omega,?_⟩
    rw [scan_next,eq,mul,Nat.add_mul,Nat.mul_assoc,
      Nat.mul_comm s (period (pick k)),Nat.add_assoc]

theorem after_writes {k n : Nat} (h : k ≤ n) :
    epoch (pick k)+10 < scan n := by
  have : pick k < pick (n+1) := pick_lt (Nat.lt_succ_of_le h)
  unfold scan epoch
  omega

/-- For each address an independently selected XOR of two writer
output changes is present in the raw answer at scan(n) + 1, and its
complement at scan(n) + 5. The two sets of answers are simultaneous. -/
theorem simultaneous (a b : Choices) (n k : Nat) (le : k ≤ n) :
    let j := site (pick k)
    let z := word a b (pick k)
    Gate (trace a b (scan n)) j (!z) false ∧
    trace a b (scan n+1) (j-1) = z ∧
    Gate (trace a b (scan n+4)) j z false ∧
    trace a b (scan n+5) (j-1) = !z := by
  intro j z
  obtain ⟨r,pos,eq⟩ := aligned le
  have a1 := reread a b (pick k) true r pos
  have a0 := reread a b (pick k) false r pos
  simp only [phase,if_true,Nat.add_zero,← eq,Bool.true_xor,Bool.not_not] at a1
  simp only [phase,Bool.false_eq_true,if_false,Bool.false_xor,
    show epoch (pick k)+4+r*period (pick k)=scan n+4 by omega] at a0
  exact ⟨a1.1,a1.2,a0⟩

/-- Every command address in the growing array also has its
complete right-hand context restored at each pass. -/
theorem full_return (a b : Choices) (c : Bool) (n k : Nat) (le : k ≤ n) :
    Above (site (pick k)-1) (trace a b (scan n+phase c)) (reference a b (pick k) c) := by
  obtain ⟨r,pos,eq⟩ := aligned le
  rw [show scan n+phase c = epoch (pick k)+phase c+r*period (pick k) by omega]
  exact restored _ _ _ _ _ pos

/-- A single unedited Rule 30 orbit. At every scan all existing
addresses supply opposite commands four ticks apart. The next
address then receives a pair of actual NOR writes. -/
theorem growing (n : Nat) :
    (∀ k ≤ n, let j := site (pick k)
      Gate (cell one (scan n)) j true false ∧
      cell one (scan n+1) (j-1) = false ∧
      Gate (cell one (scan n+4)) j false false ∧
      cell one (scan n+5) (j-1) = true) ∧
    (let j := site (pick (n+1))
     Gate (cell one (scan n+6)) (j+1) true false ∧
     cell one (scan n+7) j = false ∧
     Gate (cell one (scan n+9)) (j+1) false false ∧
     cell one (scan n+10) j = true) := by
  constructor
  · intro k le
    have h := simultaneous off off n k le
    simpa only [ordinary,word,off] using h
  obtain ⟨g,a,_,w,b,_⟩ := autonomous (pick (n+1))
  exact ⟨g,a,w,b⟩

end Rule30.NorStream
