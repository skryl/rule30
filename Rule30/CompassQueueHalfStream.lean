import Rule30.CompassQueueHalfRace

/-!
The common blank-record clock of the Queue and Ring. Its numerical
indices describe a proof, not quantities handed to the observer.
The only distances in the observer are fixed numbers of records.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Half

abbrev Link := Nat → Nat → Prop

def links (K : Link) : Nat → Nat → Nat → Prop
  | 0,t,u => t=u
  | n+1,t,u => ∃ v, K t v ∧ links K n v u

def tick (s : Nat) := s+Ring.Peak.gap s

def clock (s : Nat) : Nat → Nat
  | 0 => s
  | n+1 => tick (clock s n)

def date (s n : Nat) := clock s n-s

def Stream (K : Link) (s : Nat) : Prop :=
  ∀ i u, K (date s i) u ↔ u=date s (i+1)

variable {K : Link} {s i j : Nat}

theorem joinClock (s i j : Nat) : clock s (i+j)=clock (clock s i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,clock,clock,ih]

theorem nextClock (s n : Nat) : clock s (n+1)=clock (tick s) n := by
  rw [Nat.add_comm,joinClock];rfl

theorem elapsed (s i : Nat) : s+date s i=clock s i := by
  apply Nat.add_sub_of_le
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [clock,tick];omega

theorem opening (s : Nat) : date s 0=0 := Nat.sub_self s

theorem later (s : Nat) (lt : i<j) : date s i<date s j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e := elapsed s j
    have u := elapsed s (j+1)
    rw [clock,tick] at u
    have p : 0<Ring.Peak.gap (clock s j) := Nat.two_pow_pos _
    rcases Nat.eq_or_lt_of_le (show i≤j by omega) with z|z
    · rw [z];omega
    have := ih z
    omega

theorem nextDate (s i : Nat) : date s (i+1)=date s i+Ring.Peak.gap (s+date s i) := by
  have a := elapsed s (i+1)
  rw [clock,tick,←elapsed s i] at a
  exact Nat.add_left_cancel (by rw [a,Nat.add_assoc])

theorem Stream.take (a : Stream K s) (n i u : Nat) :
    links K n (date s i) u ↔ u=date s (i+n) := by
  induction n generalizing i with
  | zero => exact eq_comm
  | succ n ih =>
    simp only [links,a _,exists_eq_left,ih]
    rw [show i+1+n=i+(n+1) by omega]

theorem makeStream (K : Link) (s : Nat) (P : Nat → Prop)
    (initial : P 0) (carry : ∀ t, P t → P (t+Ring.Peak.gap (s+t)))
    (step : ∀ t, P t → ∀ u, K t u ↔ u=t+Ring.Peak.gap (s+t)) :
    Stream K s := by
  have holds (i : Nat) : P (date s i) := by
    induction i with
    | zero => rw [opening];exact initial
    | succ i ih => rw [nextDate];exact carry _ ih
  exact fun i u => by rw [step _ (holds i),nextDate]

end Rule30.Rotor.Front.Pair.Compass.Queue.Half
