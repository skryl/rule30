import Rule30.TrackChimePin
import Rule30.TrackChimeTrioWatch

/-! One block lasts exactly 2^21 ticks. In a nonterminal state,
at most one of the two subslots accepts the input. The times of all ports
are independent of the state, and only the focused port matters. -/
namespace Rule30.TrackChime.Trio
open Beat (Kind kind)
open TagRelay.Apex.Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1300000

def selected (x : Row) (d n : Nat) :=
  choose (reg x d (2*n)) (bit x (2*n)) (bit x (2*n+1))

def scan (u : Nat → Bool) (d : Nat) : Nat → State
  | 0 => 0
  | n+1 => latch (kind (date d n)) (scan u d n) (u n)

/-- The data line need only present the block value while requested.
Bypasses may carry unrelated stock bits. -/
def repeated (x : Row) (u : Nat → Bool) :=
  ∀n j,j<2 → Gate.asked x (2*n+j) → bit x (2*n+j)=u n

def agrees (x : Row) (d : Nat) (u : Nat → Bool) :=
  ∀n,high (kind (date d n)) (reg x d (2*n))≠reg x d (2*n) → selected x d n=u n

variable {x : Row} {u : Nat → Bool} {d n m : Nat}

theorem truthful (x : Row) (d : Nat) : agrees x d (selected x d) := fun _ _ => rfl

theorem within (d n j : Nat) (l : j<2) :
    mode d (2*n+j)=kind (date d n) ∧ focus d (2*n+j)=pin (kind (date d n)) j := by
  unfold focus mode pin
  rw [show (2*n+j)/2=n by omega,show (2*n+j)%2=j%2 by omega]
  exact ⟨rfl,rfl⟩


theorem requested (g : Armed x d) (m : Nat) :
    Gate.asked x m ↔ encode (focus d m) (reg x d m)=5 :=
  Gate.enabled (loaded g m)

private theorem feed (h : Kind) (s : State) (a b v : Bool)
    (f : encode (pin h 0) s=5 → a=v)
    (k : encode (pin h 1) (touch h (pin h 0) s a)=5 → b=v)
    (e : high h s≠s) : choose s a b=v := by decide +revert +kernel

theorem enough (g : Armed x d) (v : repeated x u) : agrees x d u := by
  intro n e
  have h (j : Nat) (l : j<2) :
      encode (pin (kind (date d n)) j) (reg x d (2*n+j))=5 → bit x (2*n+j)=u n := by
    rw [←(within d n j l).2,←requested g]
    exact v n j l
  have q := h 1 (by decide)
  rw [reg,show mode d (2*n)=kind (date d n) from (within d n 0 (by decide)).1,
    show focus d (2*n)=pin (kind (date d n)) 0 from (within d n 0 (by decide)).2] at q
  exact feed _ _ _ _ _ (h 0 (by decide)) q e

theorem block (x : Row) (d n : Nat) :
    reg x d (2*(n+1))=latch (kind (date d n)) (reg x d (2*n)) (selected x d n) := by
  rw [Nat.mul_succ,reg,reg]
  rw [show mode d (2*n)=kind (date d n) from (within d n 0 (by decide)).1,
      show focus d (2*n)=pin (kind (date d n)) 0 from (within d n 0 (by decide)).2,
      (within d n 1 (by decide)).1,(within d n 1 (by decide)).2]
  exact cycle _ _ _ _

theorem commute (a : agrees x d u) (n : Nat) : reg x d (2*n)=scan u d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block,scan,←ih]
    by_cases e : high (kind (date d n)) (reg x d (2*n))=reg x d (2*n)
    · simp [latch,e]
    rw [a n e]

theorem holds (e : reg x d m=3) (l : m≤n) : reg x d n=3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  induction k with
  | zero => exact e
  | succ k ih => rw [←Nat.add_assoc,reg,ih (by omega),closed]

theorem retry (g : Armed x d) (a : agrees x d u) (e : scan u d n=3)
    (l : 2*n≤m) (dense : Bool) : test count dense x (1048576*m+15163) := by
  rw [sensor g]
  exact ⟨_,rfl,holds ((commute a n).trans e) l⟩

theorem report (g : Armed x d) (a : agrees x d u) (dense : Bool) :
    (∃t,test count dense x t) ↔ ∃n,scan u d n=3 := by
  constructor
  · rintro ⟨t,v⟩
    obtain ⟨m,_,p⟩ := (sensor g _ _).mp v
    exact ⟨m,(commute a m).symm.trans (holds p (by omega))⟩
  rintro ⟨n,e⟩
  exact ⟨_,retry g a e (Nat.le_refl _) dense⟩

end Rule30.TrackChime.Trio
