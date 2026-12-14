import Rule30.CounterTrace
import Rule30.ArchiveMemory

/-!
One initial 1. On a uniform sequence of checkpoints the live register
gains a digit and all prior digits undergo one counter update. Separate
archive times on that same trajectory restore every earlier window
while adding the next, each wide enough for a full counter cycle.
-/
namespace Rule30.GrowingArchive
open Counter Carrier
open RawCounter (gate source target)
open Ruler (frame)

def needed (n : Nat) := ready n + tap n+1 + 4*2^n
def distance (n t : Nat) := (needed n+1)*2^(1+3*t)
def time : Nat → Nat
  | 0 => needed 0
  | n+1 => time n + distance (n+1) (time n)

def slot (n : Nat) : Int := -2*↑(time n)
def checkpoint (n : Nat) := time n+n

theorem enough (i t : Nat) : needed i < distance i t :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

theorem space (i : Nat) : needed i ≤ time i := by
  cases i with
  | zero => exact Nat.le_refl _
  | succ i =>
    have := enough (i+1) (time i)
    rw [time]
    omega

theorem ready_at (i : Nat) : ready i ≤ time i := by
  have := space i
  unfold needed at this
  omega

theorem gap (i : Nat) : 4*time i+1 < time (i+1) := by
  have p : 1+3*time i < 2^(1+3*time i) := Nat.lt_two_pow_self
  have q : 2^(1+3*time i) ≤ distance (i+1) (time i) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [time]
  omega

variable {i k : Nat}

theorem monotone (a : i ≤ k) : time i ≤ time k := by
  induction k with
  | zero => simp [show i=0 by omega]
  | succ k ih =>
    by_cases eq : i=k+1
    · simp [eq]
    have := gap k
    have := ih (by omega)
    omega

theorem disjoint (a : i < k) : slot k+↑(tap k) < -3*↑(time i) := by
  have p := gap i
  have q := monotone (show i+1 ≤ k by omega)
  have r := space k
  unfold needed at r
  unfold slot
  omega

theorem retained (a : i ≤ k) (t : Nat) (j : Int) (lo : -3*↑(time i) ≤ j) :
    frame one (time k+t) j = frame one (time i+t) j := by
  induction k with
  | zero => rw [show i=0 by omega]
  | succ k ih =>
    by_cases eq : i=k+1
    · rw [eq]
    have le : i ≤ k := by omega
    have many (a : Nat) : frame one (time k+t+a*2^(1+3*time k)) j =
        frame one (time k+t) j := by
      induction a with
      | zero => simp
      | succ a p =>
        have u := monotone le
        have q := Cascade.prefix_period one 0
          (by intro b hb; simp [one,show b ≠ 0 by omega])
          (1+3*time k) (time k+t+a*2^(1+3*time k)) (-j) (by omega)
        unfold Cascade.frame at q
        simp only [Int.zero_add,Int.sub_neg] at q
        rw [Nat.succ_mul,← Nat.add_assoc,← p]
        unfold frame
        rw [Int.add_comm j,Int.add_comm j]
        exact q
    rw [time,show time k+distance (k+1) (time k)+t =
      time k+t+(needed (k+1)+1)*2^(1+3*time k) by unfold distance;omega,
      many,ih le]

/-- The complete left-moving counter is present in each disjoint
archive slot for at least one full cycle of its own width. -/
theorem copy (a : i ≤ k) {t : Nat} (h : 2*t ≤ time i) (j : Int) (lo : 0 ≤ j) :
    run one (time k+t) (↑(time k)+slot i+j-↑t) = ray one (time i+t) j := by
  have z := retained a t (slot i+j-2*↑t) (by unfold slot;omega)
  unfold frame at z
  rw [show ↑(time k)+slot i+j-↑t = slot i+j-2*↑t+↑(time k+t) by omega,z,
    show slot i+j-2*↑t+↑(time i+t) = j-↑(time i+t) by unfold slot;omega]
  rfl

theorem cycle (a : i ≤ k) {t : Nat} (h : t ≤ 2^(i+1)) (j : Int)
    (lo : 0 ≤ j) (_hi : j ≤ tap i) :
    run one (time k+t) (↑(time k)+slot i+j-↑t) = ray one (time i+t) j := by
  have z := space i
  unfold needed at z
  rw [Nat.pow_succ] at h
  exact copy a (by omega) j lo

/-- Every assignment appears among the lower bits within the protected
interval, independently in each slot. -/
theorem displays (a : i ≤ k) (w : List Bool) (s : w.length=i+1) :
    ∃ t < 2^(i+1), ∀ b, (hb : b < w.length) →
      run one (time k+t) (↑(time k)+slot i+↑(tap b)-↑t) = w[b] := by
  have init : start w.length ≤ time i := by rw [s]; exact ready_at i
  obtain ⟨t,lt,eq,_⟩ := Counter.scan w (time i) init
  rw [s] at lt eq
  refine ⟨t,lt,?_⟩
  intro b hb
  have bound : tap b ≤ tap i := by
    by_cases e : b=i
    · rw [e];exact Nat.le_refl _
    exact Nat.le_of_lt (increasing (by omega))
  rw [cycle a (Nat.le_of_lt lt) _ (by omega) (by omega)]
  have matchAt := congrArg (fun u : List Bool => u[b]?) eq
  have z : b < (snapshot (time i+t) (i+1)).length := by rw [RawCounter.count];omega
  dsimp only at matchAt
  rw [List.getElem?_eq_getElem z,List.getElem?_eq_getElem hb,Option.some.injEq] at matchAt
  simpa only [snapshot,List.getElem_ofFn,read_eq] using matchAt

/-- The actual first i+1 digit positions all return after the jump
between two successive archive times. -/
theorem returns (i a : Nat) (j : Int) (hi : j ≤ tap i) :
    ray one (time (i+1)+a) j = ray one (time i+a) j := by
  have width : i+1 ≤ 1+3*time i := by
    have h := space i
    have h' : i < 2^i := Nat.lt_two_pow_self
    unfold needed at h
    omega
  have dv : (2^i+2^i) ∣ distance (i+1) (time i) := by
    rw [← Nat.mul_two,← Nat.pow_succ,distance]
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 width) _
  obtain ⟨q,hq⟩ := dv
  have p := ((clock i).cycle.later (show ready i ≤ time i+a by
    have := ready_at i;omega)).times q
  rw [time,show time i+distance (i+1) (time i)+a = time i+a+(2^i+2^i)*q by omega]
  exact p _ hi

theorem expands (a : i ≤ k) :
    target i (checkpoint (k+1)) =
      (target i (checkpoint k) ^^ gate (snapshot (checkpoint k) i)) := by
  have lt : tap i ≤ tap k := by
    by_cases eq : i=k
    · simp [eq]
    exact Nat.le_of_lt (increasing (by omega))
  have ready_now : ready i ≤ time k+k := Nat.le_trans (ready_at i)
    (Nat.le_trans (monotone a) (Nat.le_add_right ..))
  rw [checkpoint,checkpoint,target,returns _ _ _ (by omega),← Nat.add_assoc,
    RawCounter.reads i _ ready_now]
  exact RawCounter.next _ _ ready_now

theorem saved (a : i ≤ k) (t : Nat) (j : Int) (h : j ≤ tap i) :
    ray one (time k+t) j = ray one (time i+t) j := by
  induction k with
  | zero => rw [show i=0 by omega]
  | succ k ih =>
    by_cases eq : i=k+1
    · rw [eq]
    have hi : tap i ≤ tap k := by
      by_cases e : i=k
      · simp [e]
      exact Nat.le_of_lt (increasing (by omega))
    rw [returns _ _ _ (by omega),ih (by omega)]

theorem low (a : i ≤ k) :
    snapshot (checkpoint k) i = snapshot (time i+k) i := by
  apply List.ext_getElem
  · simp
  intro b hb _
  have p := increasing (show b<i by simpa using hb)
  simp only [snapshot,List.getElem_ofFn,read_eq,checkpoint]
  exact saved a k _ (by omega)

/-- The widening live register sees every lower assignment in any
2^i consecutive checkpoints from checkpoint i onward. -/
theorem all_controls (a : i ≤ k) (w : List Bool) (len : w.length=i) :
    ∃ t < 2^i, snapshot (checkpoint (k+t)) i = w ∧
      target i (checkpoint (k+t+1)) = (target i (checkpoint (k+t)) ^^ gate w) := by
  have s : start w.length ≤ time i+k := by
    rw [len]
    exact Nat.le_trans (RawCounter.early i) (Nat.le_trans (ready_at i) (Nat.le_add_right ..))
  obtain ⟨t,lt,z,_⟩ := Counter.scan w (time i+k) s
  rw [len,Nat.add_assoc] at z
  have now := low (i:=i) (k:=k+t) (by omega)
  rw [z] at now
  exact ⟨t,by rwa [len] at lt,now,by rw [expands (by omega : i ≤ k+t),now]⟩

end Rule30.GrowingArchive
