import Rule30.TrackSpoolQuotient
import Rule30.TwoQuotientCompile

/-!
The actual output population gives the whole next natural. The retained
register gives the next label, even when either exit halts. This is one
order encompassing an input-dependent number of counter instructions.
-/
namespace Rule30.TrackSpool.Quotient

theorem payment {d : Nat} (r : d<7) (a : Nat) (q : S) (w : Tape) (s : q.val≤d) :
    (image d a q w).count true=(a+1)*groups d q w := by
  induction w generalizing q with
  | nil => simp [image,groups]
  | cons b w ih =>
    have e : q≠7 := by intro e;subst q;change 7≤d at s;omega
    have m : (count d b q).val≤d := by
      cases b
      · exact s
      simp only [count,if_true]
      split
      · exact Nat.zero_le _
      rw [dif_pos (by omega)]
      simp only
      omega
    rw [image,List.count_append,ih _ m,groups,Nat.mul_add]
    cases b <;> by_cases c : q.val=d <;> simp [block,c,e,List.count_replicate]

theorem restore {d : Nat} (r : d<7) (a : Nat) (w : Tape) :
    (image d a 7 w).count true=w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have e : (7:S).val≠d := by omega
    rw [image,List.count_append,show count d b 7=7 by
      cases b <;> simp [count,e,show (7:S).val=7 by rfl,show 7≠d by omega],ih]
    cases b <;> simp [block,e,List.count_replicate,Nat.add_comm]

variable {Q : Type}

def label (u : Two.Quotient.Order Q) (q : S) := u.exit (decide (q=0))

theorem order (u : Two.Quotient.Order Q) (r : u.d<7) (w : Tape) :
    (label u (finished u.d w),(output u.d u.a w).count true)=u.eval (w.count true) := by
  obtain ⟨a,b⟩ := control r w
  rw [output,b,a,Two.Quotient.Order.eval,Two.Quotient.Order.accept]
  by_cases c : w.count true%(u.d+1)=0
  · rw [if_pos c,payment r _ 0 w (Nat.zero_le _),(measure r w).2]
    simp [label,Two.Quotient.Order.exit,c]
  rw [if_neg c,restore r]
  simp [label,Two.Quotient.Order.exit,c,show (7:S)≠0 by decide]

theorem long (u : Two.Quotient.Order Q) (n : Nat) : n+2≤u.cost n := by
  simp only [Two.Quotient.Order.cost]
  have h : 0≤n/(u.d+1) := Nat.zero_le _
  omega

theorem command [DecidableEq Q] (α : Two.Quotient.Alphabet Q)
    (p : Two.Quotient.Program Q) (i : Q) (u : Two.Quotient.Order Q)
    (g : p i=some u) (r : u.d<7) (w : Tape) :
    iterateSource (Two.step (Two.Quotient.table α p))
        (Two.Quotient.initial α p (i,w.count true)) (u.cost (w.count true))=
      Two.Quotient.initial α p
        (label u (finished u.d w),(output u.d u.a w).count true) := by
  rw [order u r]
  simpa only [Two.Quotient.cost,Two.Quotient.next,g] using
    Two.Quotient.command α p (i,w.count true)

end Rule30.TrackSpool.Quotient
