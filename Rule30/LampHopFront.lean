import Rule30.LampHopPath

/-!
The outgoing bit has an exact trajectory. At each tick the leading
difference moves one site east. On the original run the distant site
was still beyond the rightmost one when the command was written.
-/
namespace Rule30.Quick.LampHop
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def Front (u v : Row) (j : Int) := u j≠v j ∧ ∀ i>j, u i=v i

theorem Front.advance {u v : Row} {j : Int} (p : Front u v j) :
    Front (step u) (step v) (j+1) := by
  constructor
  · rw [step,step,show j+1-1=j by omega,p.2 (j+1) (by omega),p.2 (j+1+1) (by omega)]
    intro h
    apply p.1
    cases a : u j <;> cases b : v j <;> cases c : v (j+1) <;> cases d : v (j+1+1) <;>
      simp [localRule,a,b,c,d] at h ⊢
  intro i l
  rw [step,step,p.2 _ (by omega),p.2 _ (by omega),p.2 _ (by omega)]

theorem front (u : Row) (d : Nat) :
    Front (run (set u 5 false) d) (run (set u 5 true) d) (5+↑d) := by
  induction d with
  | zero =>
    refine ⟨by simp [run,set],?_⟩
    intro i l
    rw [run,run,set,set,if_neg (by omega),if_neg (by omega)]
  | succ n ih =>
    rw [run,run,show (5:Int)+↑(n+1)=5+↑n+1 by omega]
    exact ih.advance

/-- Nothing to the right of site two is initialized high. -/
theorem growth (t : Nat) : run (row 3) t (2+↑t)=true ∧
    ∀ j>2+(t:Int), run (row 3) t j=false := by
  induction t with
  | zero =>
    refine ⟨rfl,?_⟩
    intro i l
    obtain ⟨k,e⟩ : ∃ k : Nat, i=1+↑k := ⟨(i-1).toNat,by omega⟩
    rw [run,row,e,right]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3<2^2) (Nat.pow_le_pow_right (by decide) (by omega)))
  | succ n ih =>
    constructor
    · rw [run,step,show (2:Int)+↑(n+1)-1=2+↑n by omega,ih.1,ih.2 _ (by omega),
        ih.2 _ (by omega)];rfl
    intro j m
    rw [run,step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

namespace Trip
variable {s : Trip} {u : Row}

/-- The same high gate intervenes on both comparisons. The next
command reports 000 and delays the following start exactly when
the remote bit is the value of the returning command on the run. -/
theorem Feedback.answer (p : Feedback s u) (a b : Bool) :
    let v := run (s.path u a b) (7-s.finish%8)
    (gate true).fires v ∧
    run v 1 1=true ∧ run v 1 2=true ∧
    (alarm.fires (run v 8) ↔ b=s.last) ∧
    (Pace.clocked.fires (run v 10) ↔ b≠s.last) ∧
    (b=s.last → Pace.clocked.fires (run v 18)) := by
  have q := (p.comparison a b).actual.iff (show (b==s.last)=true ↔ b=s.last by simp)
  exact ⟨q.gateHigh,q.copies.1,q.copies.2,q.alarm,q.early,q.delay⟩

structure Fresh (s : Trip) : Prop extends Feedback s (row 3) where
  beyond : 2+(s.start:Int)<s.site
  blank : ∀ n≤s.start, run (row 3) n s.site=false
  move : ∀ n, Front (run (set (run (row 3) s.start) 5 false) n)
    (run (set (run (row 3) s.start) 5 true) n) (5+↑n)

theorem fresh (q : s.Good 3) (l : 2+(s.start:Int)<s.site) : Fresh s :=
  ⟨feedback (by decide) q,l,fun n m => (growth n).2 _ (by omega),front _⟩

end Trip
end Rule30.Quick.LampHop
