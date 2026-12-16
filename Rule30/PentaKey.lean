import Rule30.PentaSelect

/-! A chain of phase changes and single births can write any finite
word while setting the next phase. The same construction routes
two trace suffixes without needing to know the opening carry. -/
namespace Rule30.Penta

def shift (p q : Digit) := List.replicate ((q.val+5-p.val)%5) (3 : Digit)

def key (p q : Digit) : Tape → Tape
  | [] => shift p q
  | r::u => shift p r ++ 0::key r q u

theorem cleared (P : Tape) (p q : Digit) : send P p (shift p q)=⟨q,[]⟩ := by
  have h : ∀p q : Digit, clean (shift p q)=true ∧ send [] p (shift p q)=⟨q,[]⟩ := by decide +kernel
  rw [independent _ _ _ (h p q).1,(h p q).2]

theorem unlock (P : Tape) (p q : Digit) (w : Tape) :
    send P p (key p q w)=⟨q,w⟩ := by
  induction w generalizing p with
  | nil => exact cleared _ _ _
  | cons r u ih =>
    rw [key,send.append,cleared]
    change send P r (0::key r q u)=_
    rw [send]
    change pre [r] (send P r (key r q u))=_
    rw [ih];rfl

def adapt : Tape → Tape → Tape
  | p::i,q::j => key p q (adapt i j)
  | _,_ => []

theorem routed (P i j : Tape) (h : i.length=j.length) :
    Maps P i j (adapt i j) [] := by
  induction i generalizing j with
  | nil =>
    have e := List.eq_nil_of_length_eq_zero h.symm
    rw [e];exact ⟨rfl,rfl⟩
  | cons p i ih =>
    cases j with
    | nil => contradiction
    | cons q j =>
      rw [adapt]
      exact Maps.cons (unlock P p q _) (ih j (Nat.succ.inj h))

def channel (q : Bool) (i : Tape) := 0::(signal q++i)
def switch (i j : Tape) := key 0 0 (choose (adapt i j) (adapt i j))

theorem switched (P : Tape) (q : Bool) (i j : Tape) (h : i.length=j.length) :
    Maps P (channel q i) (channel q j) (switch i j) [] := by
  have a := select P q (adapt i j) (adapt i j)
  rw [ite_self] at a
  exact Maps.cons (unlock _ _ _ _) (a.follow (routed P i j h))

end Rule30.Penta
