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

/-- All four potential physical contacts carry the same sample.
A sender can alternatively drive only the focused contact. -/
def repeated (x : Row) (u : Nat → Bool) :=
  ∀n j,j<4 → bit x (4*n+j)=u n

def agrees (x : Row) (d : Nat) (u : Nat → Bool) :=
  ∀n,reg x d (4*n)≠4 → selected x d n=u n

variable {x : Row} {u : Nat → Bool} {d n m : Nat}

theorem truthful (x : Row) (d : Nat) : agrees x d (selected x d) := fun _ _ => rfl

theorem enough (d : Nat) (g : repeated x u) : agrees x d u := by
  intro n a
  have z (h : Kind) (s : State) (b : Bool) :
      s≠4 → choose h s b b b b=b := by decide +revert +kernel
  rw [selected,show bit x (4*n)=u n from g n 0 (by decide),g n 1 (by decide),g n 2 (by decide),g n 3 (by decide)]
  exact z _ _ _ a

theorem within (d n j : Nat) (l : j<4) :
    mode d (4*n+j)=kind (date d n) ∧ focus d (4*n+j)=pin (kind (date d n)) j := by
  unfold focus mode pin
  rw [show (4*n+j)/4=n by omega,show (4*n+j)%4=j%4 by omega]
  exact ⟨rfl,rfl⟩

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
