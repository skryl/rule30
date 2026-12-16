import Rule30.TrackChimePin
import Rule30.TrackChimeWatch

/-! One block lasts exactly 2^22 ticks. In a nonterminal state,
one of the four subslots accepts the input. The times of all ports
are independent of the state, and only the focused port matters. -/
namespace Rule30.TrackChime.Beat
open TagRelay.Apex.Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1300000

def selected (x : Row) (d n : Nat) :=
  choose (kind (date d n)) (reg x d (4*n)) (bit x (4*n)) (bit x (4*n+1))
    (bit x (4*n+2)) (bit x (4*n+3))

def scan (u : Nat → Bool) (d : Nat) : Nat → State
  | 0 => 0
  | n+1 => latch (kind (date d n)) (scan u d n) (u n)

/-- The data line need only present the block value while requested.
Bypasses may carry unrelated stock bits. -/
def repeated (x : Row) (u : Nat → Bool) :=
  ∀n j,j<4 → Gate.asked x (4*n+j) → bit x (4*n+j)=u n

def agrees (x : Row) (d : Nat) (u : Nat → Bool) :=
  ∀n,reg x d (4*n)≠4 → selected x d n=u n

variable {x : Row} {u : Nat → Bool} {d n m : Nat}

theorem truthful (x : Row) (d : Nat) : agrees x d (selected x d) := fun _ _ => rfl

theorem within (d n j : Nat) (l : j<4) :
    mode d (4*n+j)=kind (date d n) ∧ focus d (4*n+j)=pin (kind (date d n)) j := by
  unfold focus mode pin
  rw [show (4*n+j)/4=n by omega,show (4*n+j)%4=j%4 by omega]
  exact ⟨rfl,rfl⟩


theorem requested (g : Armed x d) (m : Nat) :
    Gate.asked x m ↔ encode (focus d m) (reg x d m)=5 :=
  Gate.enabled (loaded g m)

private theorem feed (h : Kind) (s : State) (a b c d v : Bool)
    (p : encode (pin h 0) s=5 → a=v)
    (q : encode (pin h 1) (touch h (pin h 0) s a)=5 → b=v)
    (r : encode (pin h 2) (touch h (pin h 1) (touch h (pin h 0) s a) b)=5 → c=v)
    (t : encode (pin h 3)
      (touch h (pin h 2) (touch h (pin h 1) (touch h (pin h 0) s a) b) c)=5 → d=v)
    (e : s≠4) : choose h s a b c d=v := by decide +revert +kernel

theorem enough (g : Armed x d) (v : repeated x u) : agrees x d u := by
  intro n e
  have h (j : Nat) (l : j<4) :
      encode (pin (kind (date d n)) j) (reg x d (4*n+j))=5 → bit x (4*n+j)=u n := by
    rw [←(within d n j l).2,←requested g]
    exact v n j l
  have q := h 1 (by decide)
  have r := h 2 (by decide)
  have t := h 3 (by decide)
  rw [reg,(within d n 2 (by decide)).1,(within d n 2 (by decide)).2] at t
  rw [reg,(within d n 1 (by decide)).1,(within d n 1 (by decide)).2] at r t
  rw [reg,show mode d (4*n)=kind (date d n) from (within d n 0 (by decide)).1,
    show focus d (4*n)=pin (kind (date d n)) 0 from (within d n 0 (by decide)).2] at q r t
  exact feed _ _ _ _ _ _ _ (h 0 (by decide)) q r t e

theorem block (x : Row) (d n : Nat) :
    reg x d (4*(n+1))=latch (kind (date d n)) (reg x d (4*n)) (selected x d n) := by
  rw [Nat.mul_succ,reg,reg,reg,reg]
  rw [show mode d (4*n)=kind (date d n) from (within d n 0 (by decide)).1,
      show focus d (4*n)=pin (kind (date d n)) 0 from (within d n 0 (by decide)).2,
      (within d n 1 (by decide)).1,(within d n 1 (by decide)).2,
      (within d n 2 (by decide)).1,(within d n 2 (by decide)).2,
      (within d n 3 (by decide)).1,(within d n 3 (by decide)).2]
  exact cycle _ _ _ _ _ _

theorem commute (a : agrees x d u) (n : Nat) : reg x d (4*n)=scan u d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block,scan,←ih]
    by_cases e : reg x d (4*n)=4
    · rw [e]
      exact (by decide +kernel : ∀h p q,latch h 4 p=latch h 4 q) _ _ _
    rw [a n e]

theorem holds (e : reg x d m=4) (l : m≤n) : reg x d n=4 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  induction k with
  | zero => exact e
  | succ k ih => rw [←Nat.add_assoc,reg,ih (by omega),closed]

theorem retry (g : Armed x d) (a : agrees x d u) (e : scan u d n=4)
    (l : 4*n≤m) (dense : Bool) : test count dense x (1048576*m+15163) := by
  rw [sensor g]
  exact ⟨_,rfl,holds ((commute a n).trans e) l⟩

theorem report (g : Armed x d) (a : agrees x d u) (dense : Bool) :
    (∃t,test count dense x t) ↔ ∃n,scan u d n=4 := by
  constructor
  · rintro ⟨t,v⟩
    obtain ⟨m,_,p⟩ := (sensor g _ _).mp v
    exact ⟨m,(commute a m).symm.trans (holds p (by omega))⟩
  rintro ⟨n,e⟩
  exact ⟨_,retry g a e (Nat.le_refl _) dense⟩

end Rule30.TrackChime.Beat
