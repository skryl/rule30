import Rule30.WatchHeadRatesControl

/-!
For arbitrary amounts the branch at hand one is parity equality.
When the two upper amounts differ by at most one in the specified
direction, this is equality of the full amounts. The increment in
the preceding command changes that answer at every such test.
-/
namespace Rule30.HeadRates.State
open HeadSplit (odd)

variable (s : State)

def close : Prop :=
  if s.hand then s.a 2=s.a 3 ∨ s.a 2=s.a 3+1
  else s.a 2=s.a 3 ∨ s.a 3=s.a 2+1

theorem preserved (h : s.close) :
    s.next.close ∧ (s.next.a 2=s.next.a 3 ↔ s.a 2≠s.a 3) := by
  have q := s.choice.1
  rw [close,show s.next.hand=(!s.hand) from rfl]
  cases e : s.hand <;> simp [close,e] at h q ⊢ <;> omega

theorem visits (h : s.close) (n : Nat) : (s.visit n).close := by
  induction n with
  | zero => exact h
  | succ n ih => exact ((s.visit n).preserved ih).1

theorem compare (h : s.close) (a : s.hand=true) :
    s.bits.pick=decide (s.a 2=s.a 3) := by
  simp [close,a] at h
  simp [bits,Bits.pick,a]
  rcases h with e|e
  · simp [e]
  rw [e,HeadSplit.parity]
  simp

theorem choice_after (h : s.close) (a : s.hand=false) :
    s.next.bits.pick=decide (s.next.a 2=s.next.a 3) ∧
    s.next.bits.pick=decide (s.a 2≠s.a 3) := by
  have g := s.preserved h
  have q := s.next.compare g.1 (by change (!s.hand)=true;simp [a])
  exact ⟨q,by simp only [q,g.2]⟩

theorem hand_at (n : Nat) : (s.visit (2*n)).hand=s.hand := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,visit,visit]
    change (!(!(s.visit (2*n)).hand))=s.hand
    rw [Bool.not_not,ih]

theorem branch (p : List Bool) (h : s.close) (a : s.hand=false) (n r : Nat)
    (hr : radius s p (2*n)≤r) :
    let o := HeadRates.decode (s.row p (2*n)) r
    let v := s.row p (2*n+1)
    let j := tick (2*n+1)
    let b := raw v j
    let u := HeadRates.decode v (r+736)
    let w := HeadRates.decode (run v 736) (r+736+736)
    u.a 2=o.a 2+1 ∧ u.a 3=o.a 3 ∧
    (u.a 2=u.a 3 ↔ o.a 2≠o.a 3) ∧ b.pick=decide (u.a 2=u.a 3) ∧
    (if b.pick then w.a 0=u.a 0+1 ∧ w.a 1=u.a 1
     else w.a 0=u.a 0 ∧ w.a 1=u.a 1+1) := by
  have t : radius s p (2*n+1)≤r+736 := by unfold radius tick at *;omega
  have d : radius s p (2*n+1+1)≤r+736+736 := by unfold radius tick at *;omega
  have e := (s.hand_at n).trans a
  have c := s.visits h (2*n)
  have z := (s.visit (2*n)).choice.1
  rw [e,if_neg (by decide)] at z
  dsimp only
  rw [s.fields,s.parsed p _ _ hr,s.parsed p _ _ t,s.advance,s.parsed p _ _ d,visit,visit]
  exact ⟨z.1,z.2,((s.visit (2*n)).preserved c).2,
    ((s.visit (2*n)).choice_after c e).1,(s.visit (2*n)).next.choice.2⟩

end Rule30.HeadRates.State
