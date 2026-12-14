import Rule30.NorRouting

/-!
All earlier router addresses can be revisited together indefinitely.
The nominal run chooses opposite destinations 34 ticks apart. The
diagnostic tests can independently change all three inputs at each
visit, even those omitted from the common observation clock.
-/
namespace Rule30.NorRouter
open Counter Pulse BlockReturn Writeback
open NorSweep (Gate)

variable {i j k n : Nat}

theorem left_mono (h : i ≤ j) : left j ≤ left i := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq];omega
    have := separated j
    have := ih (by omega)
    omega

theorem time_mono (h : i ≤ j) : time i ≤ time j := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq];omega
    have := ih (by omega)
    rw [next_time]
    omega

private theorem safe (x : Row) (i : Nat) (u : Input) (s : Int) (h : left i+10 < s) :
    replace x i u s = x s := by
  simp only [replace,NorStream.toggle,if_neg (by omega : s ≠ left i+10),
    if_neg (by omega : s ≠ left i+7),if_neg (by omega : s ≠ left i)]

theorem blank (p : Program) (i : Nat) : Blank (state p i) (0:Nat) := by
  intro s hs
  have init : Blank one (0:Nat) := fun _ h => decide_eq_false (by omega)
  induction i generalizing s with
  | zero =>
    have := with_room 0
    rw [state,safe _ _ _ _ (by omega),prior,← step_rows,front init _ _ hs]
  | succ i ih =>
    have := with_room (i+1)
    rw [next_state,safe _ _ _ _ (by omega),front (show Blank (state p i) (0:Nat) from ih) _ _ hs]

/-- Every subsequent diagnostic test occurs strictly to the left
of the two command addresses and both receiving gates. -/
theorem compatible (p : Program) (le : i ≤ j) :
    Above (left i-1) (state p j) (cell (state p i) (time j-time i)) := by
  induction j with
  | zero =>
    rw [show i=0 by omega]
    intro s _;simp
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]
      intro s _;simp
    have prev : i ≤ j := by omega
    intro s hs
    have a := separated j
    have b := left_mono prev
    have c := time_mono prev
    rw [next_state,safe _ _ _ _ (by omega),next_time,
      show time j+span (mode j)-time i=time j-time i+span (mode j) by omega,step_rows]
    exact (ih prev).after _ _ hs

/-- Each router starts on the context that the preceding routers
predict. The subsequent states may therefore be read in the same
physical history. -/
theorem shared (p : Program) (le : i ≤ j) (t : Nat) :
    Above (left i-1) (cell (state p j) t)
      (cell (state p i) (time j-time i+t)) := by
  rw [step_rows]
  exact (compatible p le).after _

def number (r : Nat) (b : Bool) := 2*r+b.toNat

theorem number_mode (r : Nat) (b : Bool) : mode (number r b) = b := by
  cases b <;> simp [mode,number] <;> omega

theorem schedule (r : Nat) (b : Bool) :
    time (number r b) = 2144+34*b.toNat+896*r := by
  unfold time before
  rw [number_mode]
  cases b <;> simp [base,number] <;> omega

theorem locations (r : Nat) (b : Bool) :
    left (number r b) = -2700-656*(b.toNat:Int)-1792*r := by
  rw [left,schedule,number_mode]
  cases b <;> simp [origin] <;> omega

def period (r : Nat) := delay 0 (3357+1792*r)

theorem restore (p : Program) (r : Nat) (b : Bool) (d : Nat) :
    let i := number r b
    Above (left i-1) (cell (state p i) (d*period r)) (state p i) := by
  intro i s hs
  have lo : -(↑(3357+1792*r:Nat):Int) ≤ s := by
    unfold i at hs
    rw [locations] at hs
    cases b <;> simp at hs <;> omega
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul,period,periodic (blank _ _) _ _ _ lo]
    exact ih

/-- The same sparse set of pairs for all input choices and capacities. -/
def pick : Nat → Nat
  | 0 => 0
  | k+1 => pick k + period (pick k)

theorem pick_lt (h : k < n) : pick k < pick n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have pos : 0 < period (pick n) := Nat.two_pow_pos _
    rw [pick]
    by_cases eq : k=n
    · rw [eq];omega
    have := ih (by omega)
    omega

theorem pick_mono (h : k ≤ n) : pick k ≤ pick n := by
  rcases Nat.eq_or_lt_of_le h with eq|lt
  · rw [eq];omega
  exact Nat.le_of_lt (pick_lt lt)

def visit (n : Nat) (b : Bool) := number (pick n) b

theorem visit_mono (b : Bool) (h : k ≤ n) : visit k b ≤ visit n b := by
  have := pick_mono h
  unfold visit number
  omega

theorem aligned (b : Bool) (h : k ≤ n) :
    ∃ d, time (visit n b)-time (visit k b) = d*period (pick k) := by
  unfold visit
  rw [schedule,schedule]
  induction n with
  | zero => exact ⟨0,by rw [show k=0 by omega];simp⟩
  | succ n ih =>
    by_cases eq : k=n+1
    · exact ⟨0,by rw [eq];simp⟩
    have le : k ≤ n := by omega
    have monotone := pick_mono le
    obtain ⟨r,tick⟩ := ih le
    have div : period (pick k) ∣ period (pick n) :=
      Nat.pow_dvd_pow 2 (by omega : 0+(3357+1792*pick k) ≤ 0+(3357+1792*pick n))
    obtain ⟨s,step⟩ := div
    refine ⟨r+896*s,?_⟩
    rw [show pick (n+1) = pick n + period (pick n) by rfl,step,
      Nat.add_mul,Nat.mul_assoc,Nat.mul_comm s (period (pick k))]
    omega

/-- At every common visit the *entire* suffix returns. The
intervening infinitely continued schedule remains active. -/
theorem returned (p : Program) (b : Bool) (h : k ≤ n) :
    Above (left (visit k b)-1) (state p (visit n b)) (state p (visit k b)) := by
  obtain ⟨d,eq⟩ := aligned b h
  have g := compatible p (visit_mono b h)
  rw [eq] at g
  exact fun s hs => (g _ hs).trans (restore p (pick k) b d _ hs)

/-- Both new command values reach separate NORs. The answers
demonstrate the effect on another physical cell. -/
theorem simultaneous (p : Program) (b : Bool) (h : k ≤ n) :
    let i := visit k b
    let x := state p (visit n b)
    Gate (cell x 5) (left i+7) (p i).high false ∧
    cell x 6 (left i+6) = !(p i).high ∧
    Gate (cell x 7) (left i) (p i).low false ∧
    cell x 8 (left i-1) = !(p i).low := by
  intro i x
  have eq : Above (left i-1) x (state p i) := returned p b h
  obtain ⟨hi,lo⟩ := routed p i
  have g := hi.agree (x:=cell x 5) (fun s hs => eq.after _ s (by omega))
  have f := lo.agree (eq.after 7)
  refine ⟨g,?_,f,?_⟩
  · rw [show (6:Nat)=5+1 by decide,step_rows,
      show left i+6=left i+7-1 by omega,g.result]
    simp [NorSweep.nor]
  rw [show (8:Nat)=7+1 by decide,step_rows,f.result]
  simp [NorSweep.nor]

/-- One actual orbit with no changes whatsoever. In both phases
each initial pair is 11. The selected command goes low, the
other stays high, and the two answers report which was selected. -/
theorem growing (b : Bool) (h : k ≤ n) :
    let i := visit k b
    let t := time (visit n b)
    Gate (cell one (t+5)) (left i+7) (!b) false ∧
    cell one (t+6) (left i+6) = b ∧
    Gate (cell one (t+7)) (left i) b false ∧
    cell one (t+8) (left i-1) = !b := by
  intro i t
  have g := simultaneous natural b h
  dsimp only at g
  simp only [actual,← step_rows,natural,ordinary,Input.high,Input.low,
    visit,number_mode,Bool.true_xor,Bool.not_not] at g
  exact g

end Rule30.NorRouter
